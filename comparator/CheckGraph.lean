import Lean.Data.Json

/-! Run from the project root with `lean --run comparator/CheckGraph.lean`.
Compile and export the two modules separately, then check the exports with Lake Comparator.
-/

open System IO.Process

private def referenceSHA256 := "f6b452ac68c7b662157c1c9a3614ef5189122b486196de73c61826c5d9e9f9da"
private def target := "GraphChallenge.independent_challenge"
private def bwrap := "/usr/bin/bwrap"
private def axioms := #["propext", "Quot.sound", "Classical.choice"]

-- Lake's primitiveTargets for the pinned Lean toolchain.
private def primitives := #[
  "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq",
  "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
  "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
  "optParam", "autoParam", "semiOutParam", "outParam", "Quot", "Quot.mk", "Quot.lift", "Quot.ind"]

private def config := json% {
  challenge_module: "Challenge", solution_module: "Solution", theorem_names: [$(target)],
  definition_names: [], permitted_axioms: $(axioms), external_kernels: {
    nanoda: ["nanoda_bin"], "con-leche": ["con-leche"], "con-ron": ["con-ron"]
  }
}

private def checked (cmd : String) (args : Array String) : IO Unit := do
  let code ← (← spawn {cmd, args}).wait
  unless code == 0 do throw <| IO.userError s!"{cmd} exited with code {code}"

private def library (pkg : FilePath) : IO String := do
  return (← IO.FS.realPath (pkg / ".lake/build/lib/lean")).toString

-- Only Mathlib and the built dependencies in its own manifest are visible to the reference.
private def mathlibPaths : IO (Array String) := do
  let packages : FilePath := ".lake/packages"
  let mathlib := packages / "mathlib"
  let manifest ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile (mathlib / "lake-manifest.json"))
  let mut paths := #[← library mathlib]
  for pkg in ← IO.ofExcept ((manifest.getObjVal? "packages").bind (·.getArr?)) do
    let dir := packages / (← IO.ofExcept (pkg.getObjValAs? String "name"))
    if ← (dir / ".lake/build/lib/lean").isDir then
      paths := paths.push (← library dir)
  return paths

private def compileExport (root out : FilePath) (libs : Array String) (name : String)
    (source : FilePath) (flags : Array String := #[]) : IO Unit := do
  IO.println s!"Compiling and exporting {name}"
  IO.FS.createDir (out / name)
  let path := String.intercalate ":" (["/home/output"] ++ libs.toList ++ [s!"{root}/lib/lean"])
  let sandbox := #["--ro-bind", "/", "/", "--tmpfs", "/home", "--tmpfs", "/root",
    "--tmpfs", "/tmp", "--tmpfs", "/run/user", "--dev", "/dev", "--proc", "/proc",
    "--clearenv", "--unshare-all", "--die-with-parent", "--new-session",
    "--ro-bind", root.toString, root.toString, "--setenv", "PATH", s!"{root}/bin:/usr/bin:/bin",
    "--setenv", "HOME", "/tmp", "--setenv", "LEAN_PATH", path] ++
    libs.flatMap (fun p => #["--ro-bind", p, p]) ++
    #["--bind", (out / name).toString, "/home/output", "--ro-bind", source.toString,
      s!"/home/work/{name}.lean", "--chdir", "/home/work", "--"]
  checked bwrap (sandbox ++ #[s!"{root}/bin/lean", "-R", ".", "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false"] ++ flags ++ #["-o", s!"/home/output/{name}.olean", s!"{name}.lean"])
  -- Stream the large export directly into the run directory.
  IO.FS.withFile (out / s!"{name}.ndjson") .write fun file => do
    let child ← spawn {
      cmd := bwrap
      stdout := .piped
      args := sandbox ++ #[s!"{root}/bin/leanexport", name, "--", target] ++ axioms ++ primitives }
    repeat
      let bytes ← child.stdout.read 65536
      if bytes.isEmpty then break
      file.write bytes
    unless (← child.wait) == 0 do throw <| IO.userError s!"Export failed for {name}"

private def judge (root out : FilePath) (candidate : String) : IO Unit := do
  let result ← output {
    cmd := s!"{root}/bin/lake"
    args := #["comparator", "--config", s!"{out}/graph.json",
      "--challenge-from-export", s!"{out}/Challenge.ndjson",
      "--solution-from-export", s!"{out}/{candidate}.ndjson"]
    env := #[("COMPARATOR_BWRAP", some bwrap), ("PATH", some s!"{root}/bin:/usr/bin:/bin"),
      ("TMPDIR", some out.toString)] }
  let log := result.stdout ++ result.stderr
  IO.FS.writeFile (out / s!"{candidate}.log") log
  if candidate == "Challenge" then
    unless result.exitCode == 1 && log.contains "Illegal axiom detected: 'sorryAx'" do
      throw <| IO.userError s!"Expected rejection of the admitted reference, got {result.exitCode}\n{log}"
    IO.println "Rejected the admitted reference as expected (sorryAx)."
  else
    IO.print log
    let lines := log.splitOn "\n"
    unless result.exitCode == 0 && lines.contains "Your solution is okay!" &&
        ["Lean default", "nanoda", "con-leche", "con-ron"].all (fun k => lines.contains s!"{k} kernel accepts the solution") do
      throw <| IO.userError s!"Graph verification failed (exit {result.exitCode})"

def main : IO Unit := do
  let src ← IO.FS.realPath "comparator"
  let reference ← IO.FS.readFile (src / "GraphChallenge.lean")
  let digest ← run {cmd := "/usr/bin/sha256sum"} (some reference)
  unless digest.startsWith (referenceSHA256 ++ " ") do
    throw <| IO.userError s!"GraphChallenge.lean SHA256 mismatch, got {digest}"
  IO.println s!"Verified GraphChallenge.lean SHA256 {referenceSHA256}"
  checked "lake" #["build", "VCSimpler.FO.DecidableFirstOrderCounterexample"]
  let root : FilePath := (← run {cmd := "lean", args := #["--print-prefix"]}).trimAscii.toString
  IO.FS.createDirAll ".lake/comparator"
  let tmp ← run {cmd := "/usr/bin/mktemp", args := #["-d", ".lake/comparator/run.XXXXXXXX"]}
  let out ← IO.FS.realPath tmp.trimAscii.toString
  IO.println s!"Check directory: {out}"
  IO.FS.writeFile (out / "graph.json") config.pretty
  -- Only the temporary reference gets an admitted theorem. It must fail as a solution.
  let challenge := out / "Challenge.lean"
  IO.FS.writeFile challenge (reference ++ s!"\ntheorem {target} : GraphChallenge.Statement := by sorry\n")
  let libs ← mathlibPaths
  try
    compileExport root out libs "Challenge" challenge
    judge root out "Challenge"
    let solutionLibs := libs ++ #[← library ".lake/packages/TauCeti", ← library "."]
    compileExport root out solutionLibs "Solution" (src / "GraphSolution.lean") #["-DwarningAsError=true"]
    judge root out "Solution"
  finally
    for name in ["Challenge.ndjson", "Solution.ndjson"] do
      let file := out / name
      if ← file.pathExists then IO.FS.removeFile file
