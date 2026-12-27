"""Offline, one-thread verification with prebuilt mathlib 4.19.0.

Usage: set LEAN150_MATHLIB to the mathlib directory with its dependencies
and LEAN150_LEAN to the actual executable in the Lean 4.19.0 toolchain.
Run python verify.py in this directory. No network access or installs.
"""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|skipKernelTC|"
    r"run_tac|run_cmd|sorryAx|allowUnsafeReducibility)\b"
)
PAPER_SHA256 = "7860319e3bbf6a2c3d6b05fc53d9b3d53d92e438c60ec292714f01a7ab098124"
BASE_COMMIT = "80ee0ce43b6d1e385cb53527f71993d74ab97d05"

def require(test, message):
    if not test:
        raise SystemExit(message)

def free_mib():
    if os.name != "nt":
        return None
    import ctypes as C
    state = (C.c_ulonglong*8)()
    state[0] = C.sizeof(state)
    require(C.windll.kernel32.GlobalMemoryStatusEx(C.byref(state)), "memory check failed")
    return state[2] // (1024*1024)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def contents(name):
    return (ROOT / (name + ".lean")).read_text(encoding="utf-8-sig")

def sources():
    modules = {f.stem for f in ROOT.glob("*150.lean")}
    order, dependencies, active = [], {}, set()
    def visit(n):
        require(n in modules and n not in active, "missing or circular import: " + n)
        if n in order:
            return
        active.add(n)
        source = contents(n)
        match = FORBIDDEN.search(source)
        require(not match, n + ": forbidden token " + str(match))
        dependencies[n] = []
        for dep in re.findall(r"^import (\S+)", source, re.M):
            if dep.startswith("Mathlib."):
                continue
            dependencies[n].append(dep)
            visit(dep)
        active.remove(n)
        order.append(n)
    visit("Single150")
    require(set(order) == modules, "unreachable sources: " + str(modules-set(order)))
    return order, dependencies

def options():
    if os.name != "nt":
        return {}
    return {"creationflags": subprocess.CREATE_NO_WINDOW | subprocess.BELOW_NORMAL_PRIORITY_CLASS}

def setup():
    for key in ["LEAN150_LEAN", "LEAN150_MATHLIB"]:
        require(os.environ.get(key), "set the path in " + key)
    exe = Path(os.environ["LEAN150_LEAN"]).resolve()
    lib = Path(os.environ["LEAN150_MATHLIB"]).resolve()
    version_file = (lib / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(version_file == "leanprover/lean4:v4.19.0", "mathlib toolchain mismatch")
    version = subprocess.check_output([str(exe), "--version"], **options()).decode().strip()
    require(re.search(r"version 4\.19\.0\b", version), "Lean version mismatch")
    packages = sorted((lib / ".lake/packages").iterdir())
    paths = [ROOT] + [d/".lake/build/lib/lean" for d in [lib, *packages]]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
               LEAN_SYSROOT=str(exe.parent.parent), LEAN_NUM_THREADS="1")
    return exe, env, version, version_file

def arguments(n):
    return ["-j", "1", "-DwarningAsError=true", "-o", n+".olean", n+".lean"]

def audit(n, text):
    require("warning:" not in text and "error:" not in text, n + ": diagnostics")
    names = re.findall(r"^#print axioms (\S+)", contents(n), re.M)
    for name in names:
        hit = re.search(re.escape("'"+name+"' depends on axioms: ")+r"\[([^\]]*)\]", text)
        require(("'" + name + "' does not depend on any axioms") in text
                or (hit and set(x.strip() for x in hit[1].split(",")) <= FOUNDATIONS), name)
    return names

def run(n, exe, env):
    src = ROOT/(n+".lean")
    log = src.with_suffix(".log")
    free = free_mib()
    print(n, "one Lean thread", free, "MiB free" if free is not None else "", flush=True)
    before = digest(src)
    start = time.monotonic()
    p = subprocess.run([str(exe), *arguments(n)], cwd=ROOT, env=env,
                       capture_output=True, **options())
    text = (p.stdout+p.stderr).decode("utf-8", "replace").replace("\r", "")
    log.write_bytes(text.encode("utf-8"))
    elapsed = round(time.monotonic()-start, 2)
    print("exit", p.returncode, elapsed, "s", flush=True)
    if p.returncode:
        print(text[:12500])
        raise SystemExit(p.returncode)
    require(before == digest(src), n + ": source changed during verification")
    audit(n, text)
    rec = dict(module=n, args=arguments(n),
               checked_at=datetime.datetime.now().astimezone().isoformat(),
               elapsed=elapsed, source_sha256=before,
               object_sha256=digest(src.with_suffix(".olean")), log_sha256=digest(log))
    src.with_suffix(".json").write_text(json.dumps(rec,indent=2), encoding="utf-8")

def report(order, deps, version, toolchain):
    records, names, times = [], [], {}
    for n in order:
        src = ROOT / (n+".lean")
        obj, log = src.with_suffix(".olean"), src.with_suffix(".log")
        rec = json.loads(src.with_suffix(".json").read_text(encoding="utf-8"))
        require(rec["module"] == n and rec["args"] == arguments(n), n + ": command mismatch")
        for field, path in [("source",src), ("object",obj), ("log",log)]:
            require(rec[field+"_sha256"] == digest(path), n + ": stale " + field)
        names.extend(audit(n,log.read_text(encoding="utf-8")))
        times[n] = datetime.datetime.fromisoformat(rec["checked_at"])
        require(all(times[x] <= times[n] for x in deps[n]), n + ": rebuild after dependency")
        records.append(dict(rec, imports=deps[n]))
    require(len(names) == len(set(names)) and len(names) == 39, "incomplete axiom report")
    summary = dict(lean=version, mathlib_toolchain=toolchain, source_paper_sha256=PAPER_SHA256, base_commit=BASE_COMMIT,
                   exit_code=0, modules=len(records), explicit_axiom_checks=len(names),
                   allowed_logical_foundations=sorted(FOUNDATIONS),
                   declarations_checked=names, verification=records)
    (ROOT/"VERIFIED.json").write_bytes((json.dumps(summary,indent=2)+"\n").encode("utf-8"))
    print("verified", len(records), "modules and", len(names), "explicit axiom checks")

if __name__ == "__main__":
    order, deps = sources()
    exe, env, version, toolchain = setup()
    selected = sys.argv[1:]
    if not selected or selected == ["--report"]:
        if not selected:
            for module in order:
                run(module, exe, env)
        report(order, deps, version, toolchain)
    else:
        for module in selected:
            require(module in order, "unknown module: " + module)
            run(module, exe, env)

