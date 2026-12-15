"""Rebuild and kernel-replay the paper and machine simulations in isolation.

At the repository root run python -B -X utf8 outputs/oracle-publication/verify_regan.py
with Lean v4.12.0 and its matching Mathlib. If necessary set LEAN to the
executable and include Mathlib and its dependencies in LEAN_PATH.
"""
import os, re, shutil, subprocess, tempfile
from pathlib import Path

repo = Path(__file__).resolve().parents[2]
modules = """
ReganComplete OracleTape TapeCompiler TapeBlocks TapeStacks TapeRegisters
TapeQuery TapeClock TapeLink TapeRaw TapeFunctions TapeLoops TapeController
TapeUniversal OracleSimulation TapeArithmetic TapeClosures TapeCost TapeRoot
TapeEnvironment TapeScaled TapeReserved TapeCalls TapeBinary TapeRuntimeCost
TapeDecode TapeEligibility TapeSelector TapeReturn TapeResume TapeHost
TapeLiterals TapeBuilders TapeShapes TapeAction TapeCases TapeAccess
TapeEnumerate TapeTabulate TapeExhaust TapeNest TapeReports TapeCapacity
TapeEquivalence TapeBranches TapeStrings TapeFlat TapeStandard
TapePorts TapeFrames TapePlain TapeClasses
""".split()
sources = [repo / "outputs" / (name+".lean") for name in modules]
replay = repo / "outputs/carry-publication/formal/Replay.lean"
bundled = repo / "work/lean-4.12.0-windows/bin/lean.exe"
exe = os.environ.get("LEAN", str(bundled) if bundled.is_file() else shutil.which("lean"))
if not exe:
    raise SystemExit("Lean 4.12.0 is required")
version = subprocess.check_output([exe,"--version"],encoding="utf8")
if "4.12.0," not in version:
    raise SystemExit(version)
print(version.strip(),flush=True)
for source in sources:
    src = source.read_text(encoding="utf-8-sig")
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|partial)\b",src):
        raise SystemExit(f"Unexpected proof escape or declaration in {source}")
lake = repo/"work/m/.lake"
libs = [lake/"build/lib"] + [p/"build/lib" for p in sorted((lake/"packages").glob("*/.lake"))]
with tempfile.TemporaryDirectory(prefix="regan-check-") as dest:
    paths = [dest]+[str(p) for p in libs if p.is_dir()]
    if os.getenv("LEAN_PATH"):
        paths.append(os.environ["LEAN_PATH"])
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(paths))
    def call(*args):
        log = subprocess.run([exe,*args],env=env,encoding="utf8",stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        print(log.stdout,end="",flush=True)
        log.check_returncode()
        return log.stdout
    required = set("""
        paper Tape.oracle_classes Tape.uniform_equivalence Tape.standard_in_time
        Tape.TM.table_poly Tape.vm_table_uniform Tape.oracle_semantics Tape.TM.universal_table
        Tape.TM.universal_vm_table Tape.TM.uniformInline Tape.TM.uniformDet
        Tape.TM.clipping_regression Tape.TM.costFn Tape.TM.ambientInline Tape.TM.clocked_join
        Tape.TM.clocked_exceptions Tape.TM.fragment_clocked Tape.TM.fragment_classes
        Tape.TM.fragment_uniform Tape.TM.tag4_program Tape.TM.tag7_program Tape.TM.pow_compare
        Tape.TM.runtime_cost Tape.TM.word_ok Tape.TM.eligibility Tape.TM.eligible_pay
        Tape.TM.staged_fn Tape.TM.select_levels Tape.TM.StackVM.table_path
        Tape.TM.StackVM.supplier_join Tape.TM.StackVM.supplier_reply Tape.TM.StackVM.literal_ok
        Tape.TM.StackVM.advance_ok Tape.TM.StackVM.full_driver Tape.TM.StackVM.access
        Tape.TM.StackVM.key_cover Tape.TM.StackVM.read_grown Tape.TM.StackVM.replayVM_eq
        Tape.TM.StackVM.nestTable_eq Tape.TM.StackVM.reportTable_eq
        Tape.TM.StackVM.reportBook_spec Tape.TM.StackVM.equipped_spec Tape.packet_uniform
        Tape.universal_run Tape.run_to_tape Tape.time_eq_standard Tape.classes Tape.full_uniform
        Tape.polynomial_equivalence Tape.eval_iff_paths Tape.path_classes Tape.path_uniform
        Tape.oracle_multitape_equivalence
        Tape.TM.Strings.validate_ok Tape.TM.Strings.accepted_input Tape.TM.Strings.all_strings
        Tape.string_simulation Tape.string_compilation Tape.time_iff_string_time
        Tape.string_uniform Tape.universal_string_machine Tape.standard_oracle_equivalence
        Tape.Port.simulation Tape.Port.decides Tape.Port.answer_lift Tape.Port.from_strings
        Tape.Port.to_strings Tape.Port.raw_classes Tape.Port.raw_uniform
        Tape.Port.fixed_word_oracle Tape.Port.fixed_string_oracle
        Tape.Port.collapse_word Tape.Port.collapse_string Tape.Port.multitape_equivalence
        Tape.Port.unrelativized
    """.split())
    for source in sources:
        text = call("--root="+str(source.parent),"-o",Path(dest)/(source.stem+".olean"),source)
        roots = re.findall(r"'Cofinal\.([\w.]+)' depends on axioms: \[([^\]]*)\]",text)
        if len(roots)!=source.read_text(encoding="utf-8-sig").count("#print axioms"):
            raise SystemExit(f"Missing theorem reports from {source}")
        if any(set(xs.split(", ")) - {"propext","Classical.choice","Quot.sound"} for _,xs in roots):
            raise SystemExit(f"Unexpected dependency in {source}")
        required.difference_update(n for n,_ in roots)
    if required:
        raise SystemExit(f"Missing reports for {sorted(required)}")
    call("--run",replay,*modules)
