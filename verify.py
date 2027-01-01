"""Build the four-pair result in an empty directory with external libraries only."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent


def require(condition, what):
    if not condition:
        raise ValueError(what)


def check_sources():
    cfg = json.loads((HERE / "verification.json").read_bytes())
    for name, digest in cfg["hashes"].items():
        require(Path(name).name == name, name)
        actual = hashlib.sha256((HERE / name).read_bytes()).hexdigest()
        require(actual == digest, f"Changed file: {name}. Check for line ending changes.")
    order = cfg["proofModules"]
    require(len(order) == len(set(order)) == 16, "Proof modules")
    groups = cfg["groups"]
    covered = ["MO239499Five"] + [n for group in groups for n in group]
    require(covered == order, "Kernel replay coverage")
    for i, name in enumerate(order):
        s = (HERE / (name + ".lean")).read_text(encoding="utf8")
        deps = re.findall(r"^(?:(?:public|private|meta) )?import\s+(\S+)", s, re.M)
        local = [n for n in deps if n in order]
        require(local == cfg["imports"][name] and all(n in order[:i] for n in local), name)
        require(all(n in local or n.startswith("Mathlib.") or n == "Std" for n in deps),
                f"Unexpected import in {name}")
    print(f"Verified {len(cfg['hashes'])} file hashes and the local import order.", flush=True)
    import check_rows
    stats = check_rows.run(HERE)
    require(stats == cfg["arithmetic"], "Arithmetic totals")
    print(f"Recomputed {stats['primes']} primes and {stats['witnesses']} norm witnesses.", flush=True)
    return cfg


def environment(d, cfg, exe, mathlib, packages):
    tool = (HERE / "lean-toolchain").read_text(encoding="utf8").strip()
    (d / "lean-toolchain").write_bytes((tool + "\n").encode())
    env = os.environ.copy()
    for name in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PATH", "LEAN_PACKAGE_PATH",
                 "LEAN_SERVER_OPTIONS", "LAKE_HOME"):
        env.pop(name, None)
    version = subprocess.check_output([exe, "--version"], cwd=d, env=env, text=True)
    require("version 4.33.1," in version and cfg["leanCommit"] in version, version)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True)
    require(revision.strip() == cfg["mathlib"], "Mathlib checkout mismatch")
    if packages is None:
        sub = mathlib / ".lake" / "packages"
        packages = sub if (sub / "batteries").is_dir() else mathlib.parent
    libraries = []
    for name in cfg["libraries"]:
        root = mathlib if name == "mathlib" else packages / name
        lib = root / ".lake" / "build" / "lib" / "lean"
        require(lib.is_dir(), f"Build or fetch the external library at {root}")
        for n in cfg["proofModules"]:
            require(not (lib / (n + ".olean")).exists(), f"Unexpected {n} in {lib}")
        libraries.append(str(lib))
    env["LEAN_PATH"] = os.pathsep.join([str(d)] + libraries)
    print(f"Lean and Mathlib match. Using {len(libraries)} external libraries.", flush=True)
    return env


def invoke(exe, d, env, key, args, logs):
    started = datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")
    tick = time.perf_counter()
    print(f"Checking {key}", flush=True)
    run = subprocess.run([str(exe), *args], cwd=d, env=env, capture_output=True)
    output = (run.stdout + run.stderr).decode("utf8", "replace").replace("\r", "")
    elapsed = round(time.perf_counter() - tick, 2)
    row = dict(options=args, exit=run.returncode, started=started, seconds=elapsed,
               finished=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"))
    if logs:
        (logs / (key + ".log")).write_bytes(output.encode("utf8"))
        (logs / (key + ".json")).write_bytes(json.dumps(row, indent=2).encode("utf8"))
    if run.returncode:
        raise RuntimeError(f"{key} failed ({run.returncode})\n{output}")
    print(f"Passed {key} in {elapsed}s", flush=True)
    return output

def replay(exe, d, env, group, logs=None):
    key = "Kernel-" + group[0]
    args = ["--run", "ReplayModules.lean", *group]
    output = invoke(exe, d, env, key, args, logs)
    match = re.search(r"Kernel replay passed for (\d+) declarations from (\d+) local modules\.", output)
    if not match or int(match[2]) != len(group) or not int(match[1]):
        raise ValueError(f"Unexpected kernel output for {key}\n{output}")
    return int(match[1])


def check_audit(output, cfg):
    pairs = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    require(len(pairs) == len(output.splitlines()) == len(cfg["targets"]) == 166,
            "Unexpected axiom report length")
    require(dict(pairs) == cfg["targets"], "Axiom report changed")
    for name, value in pairs:
        require(set(filter(None, value.split(", "))) <= {"propext", "Classical.choice", "Quot.sound"}, name)
    print("Verified all 166 axiom reports.", flush=True)


def build(d, cfg, env, exe, jobs):
    names = cfg["proofModules"]
    for key in cfg["hashes"]:
        if key.endswith(".lean"):
            shutil.copyfile(HERE / key, d / key)

    def compile_one(name):
        options = cfg["buildOptions"][name]
        require(options == ["-j1" if name == "MO239499Five" else "-j2",
                            "-DwarningAsError=true", "-DautoImplicit=false",
                            "-DrelaxedAutoImplicit=false", "-o", name + ".olean", name + ".lean"],
                f"Unexpected options for {name}")
        report = invoke(exe, d, env, name, options, None)
        require((d / (name + ".olean")).is_file(), f"{name}.olean missing")
        if name == "AuditMO239499Four":
            check_audit(report, cfg)
        else:
            require(not report.strip(), f"Unexpected output for {name}\n{report}")

    # Each round starts only after the preceding dependencies have succeeded.
    done = set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) < len(names):
            ready = [n for n in names if n not in done and set(cfg["imports"][n]) <= done]
            require(ready, "No ready modules")
            list(pool.map(compile_one, ready))
            done.update(ready)
        compile_one("AuditMO239499Four")
        refs = invoke(exe, d, env, "CheckReferences", ["--run", "CheckReferences.lean", *names], None)
        require(refs == cfg["references"], "Unexpected reference check")
        print(refs.strip(), flush=True)
        old = invoke(exe, d, env, "ReplayLocal", ["--run", "ReplayLocal.lean", names[0]], None)
        require(old == cfg["fiveReplay"], "Unexpected five-pair replay")
        counts = list(pool.map(lambda g: replay(exe, d, env, g), cfg["groups"]))
    require(counts == cfg["replayCounts"], "Unexpected kernel counts")
    print(f"All modules passed. Replayed 3639 earlier declarations and {sum(counts)} new entries.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="check files and arithmetic without Lean")
    parser.add_argument("--mathlib", type=Path, help="built Git checkout of Mathlib")
    parser.add_argument("--packages", type=Path, help="directory containing the dependency checkouts")
    parser.add_argument("--lean", default="lean", help="Lean executable (default: lean on PATH)")
    parser.add_argument("--build-dir", type=Path, help="create a new directory and keep the proof build there")
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3), default=1, help="parallel Lean processes")
    args = parser.parse_args()
    if not args.sources_only and not args.mathlib:
        parser.error("supply --mathlib for a clean build, or use --sources-only")
    cfg = check_sources()
    if args.sources_only:
        print("Source and arithmetic checks only. Lean was not run.")
        return
    exe = shutil.which(args.lean)
    require(exe, f"Cannot locate {args.lean}")
    exe = str(Path(exe).absolute())
    def build_here(d):
        env = environment(d, cfg, exe, args.mathlib.resolve(),
                          args.packages.resolve() if args.packages else None)
        build(d, cfg, env, exe, args.jobs)

    if args.build_dir:
        target = args.build_dir.resolve()
        target.mkdir(exist_ok=False)
        print(f"Keeping the clean build at {target}", flush=True)
        build_here(target)
    else:
        with tempfile.TemporaryDirectory(prefix="MO239499-Four-") as tmp:
            build_here(Path(tmp).resolve())


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    main()
