"""Replay under Lean 4.33.1 with the pinned Mathlib libraries on LEAN_PATH."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile

def require(test, message):
    if not test:
        raise SystemExit(message)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Path to the pinned Lean executable")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    config = json.loads((here / "verification.json").read_bytes())
    for rel, expected in config["hashes"].items():
        digest = hashlib.sha256((here / rel).read_bytes()).hexdigest()
        require(digest == expected, "Hash mismatch in " + rel)
    exe = shutil.which(args.lean)
    require(exe, "Lean is missing")
    version = subprocess.check_output([exe, "--version"], encoding="utf-8").strip()
    print(version, flush=True)
    require("version 4.33.1," in version, "Use Lean 4.33.1")
    paths = [str(Path(x).resolve()) for x in os.environ.get("LEAN_PATH", "").split(os.pathsep) if x]
    with tempfile.TemporaryDirectory(prefix="MO239499-seven-") as folder:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, *paths]))
        for name in config["order"]:
            filename = name + ".lean"
            shutil.copyfile(here / filename, Path(folder) / filename)
            command = [exe, *config["options"], "-o", name + ".olean", filename]
            run = subprocess.run(command, cwd=folder, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, encoding="utf-8", timeout=1800)
            require(run.returncode == 0, name + " failed\n" + run.stdout)
            expected = (here / (name + ".log")).read_text(encoding="utf-8")
            require(run.stdout == expected, name + " produced unexpected output\n" + run.stdout)
            print(name, "passed", flush=True)
        replay = "ReplayLocal.lean"
        shutil.copyfile(here / replay, Path(folder) / replay)
        cmd = [exe, *config["options"], "--run", replay, *config["kernelModules"]]
        result = subprocess.run(cmd, cwd=folder, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8", timeout=1800)
        require(result.returncode == 0, "Kernel replay failed\n" + result.stdout)
        require(result.stdout == (here / "ReplayLocal.log").read_text(encoding="utf-8"),
                "Kernel replay produced unexpected output\n" + result.stdout)
        print(result.stdout, end="")
    print(config["axiomChecks"], "axiom reports matched")

if __name__ == "__main__":
    main()
