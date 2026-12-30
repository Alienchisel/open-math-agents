"""Rebuild MO239499Five and its independent claim tests with Lean 4.33.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def output(command, folder, env, timeout):
    run = subprocess.run(command, cwd=folder, env=env, encoding="utf-8", timeout=timeout,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(run.returncode == 0, f"Failed {command[-1]}\n{run.stdout}")
    return run.stdout


def verify_files(here, cfg):
    for name, expected in cfg["hashes"].items():
        digest = hashlib.sha256((here / name).read_bytes()).hexdigest()
        require(digest == expected, f"Hash mismatch in {name}")
    print("Verified", len(cfg["hashes"]), "file hashes.", flush=True)
    for script, reference in cfg["arithmetic"].items():
        command = [sys.executable, "-B", "-X", "utf8", str(here / script)]
        actual = output(command, here, dict(os.environ, PYTHONOPTIMIZE=""), 120)
        require(actual == (here / reference).read_text(encoding="utf-8"),
                f"{script} output differs from {reference}\n{actual[:1200]}")
        print(script, "passed", flush=True)


def verify_lean(here, cfg, lean, build):
    exe = shutil.which(lean)
    require(exe, "Lean is missing")
    version = subprocess.check_output([exe, "--version"], encoding="utf-8").strip()
    require("version 4.33.1," in version, "Use Lean 4.33.1")
    print(version, flush=True)
    paths = [str(Path(x).resolve()) for x in os.environ.get("LEAN_PATH", "").split(os.pathsep) if x]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), *paths]))
    for name in cfg["order"] + ["CheckReferences", "ReplayLocal"]:
        f = name + ".lean"
        shutil.copyfile(here / f, build / f)
        check = name in cfg["order"]
        opts = ["-o", name + ".olean", f] if check else ["--run", f, *cfg["kernelModules"]]
        actual = output([exe, *cfg["options"], *opts], build, env, 5400)
        reference = (here / (name + ".log")).read_text(encoding="utf-8")
        require(actual == reference, f"Unexpected output of {f}\n{actual[:1800]}")
        if check:
            print(f, "passed", flush=True)
        else:
            print(actual, end="", flush=True)
    print(cfg["axiomChecks"], "axiom reports matched.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Path to the pinned Lean executable")
    parser.add_argument("--arithmetic-only", action="store_true",
                        help="Check hashes and exact arithmetic without running Lean")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    cfg = json.loads((here / "verification.json").read_bytes())
    verify_files(here, cfg)
    if not args.arithmetic_only:
        with tempfile.TemporaryDirectory(prefix="MO239499-five-") as folder:
            verify_lean(here, cfg, args.lean, Path(folder))


if __name__ == "__main__":
    main()
