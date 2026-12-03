/-
# Graphplay.Toolkit.Report

Render a `CompilerSpec` and its equitable marked-quotient reduction as a
Markdown report, driving `Graphplay.Simulate` to evaluate the reduced
continuous-time quantum walk (CTQW) search probabilities numerically.

All numerical scan values are computed directly by `Simulate.evolveState` on the
symmetrized marked-cell quotient Hamiltonian `H = -γ A_sym - P_M` (and its
Laplacian counterpart `H_L = γ L_sym - P_M`) and are labeled honestly as
floating-point evaluations rather than formal proofs.
-/
import Graphplay.Toolkit.Bundle
import Graphplay.Toolkit.Spec
import Graphplay.Simulate

namespace Graphplay
namespace Toolkit

open Toolkit

/-! ## Float formatting helpers -/

/-- Format a `Float` rounded to 6 decimal places for readable reports. -/
def fmtFloat (x : Float) (_digits : Nat := 6) : String :=
  if x == 0.0 then "0"
  else toString (Simulate.roundTo 6 x)

/-- Format a list of floats, eliding the middle if it exceeds `maxItems`. -/
def fmtVals (xs : List Float) (maxItems : Nat := 18) : String :=
  if xs.length ≤ maxItems then
    String.intercalate ", " (xs.map fmtFloat)
  else
    let head := xs.take (maxItems / 2)
    let tail := xs.drop (xs.length - (maxItems - maxItems / 2))
    String.intercalate ", " (head.map fmtFloat) ++ ", ..., " ++
      String.intercalate ", " (tail.map fmtFloat)

/-- Pad a string on the left to `width` characters. -/
def padLeft (s : String) (width : Nat) : String :=
  let n := s.length
  if n ≥ width then s
  else String.ofList (List.replicate (width - n) ' ') ++ s

/-- Render an `n × n` matrix with row/column labels in fixed-width columns. -/
def fmtMatrix (mat : List (List Float)) (labels : List String) : String :=
  let width := List.foldr max 9 (labels.map String.length)
  let header := padLeft "" width ++ " " ++
    String.intercalate " " (labels.map (padLeft · width))
  let rows := (labels.zip mat).map fun (lab, row) =>
    let cells := String.intercalate " " (row.map (fun x => padLeft (fmtFloat x) width))
    padLeft lab width ++ " " ++ cells
  String.intercalate "\n" (header :: rows)

/-! ## Numerical CTQW quotient evaluation via `Graphplay.Simulate` -/

/-- Suggested adjacency hopping rate `γ = 1 / max_degree` (Childs–Goldstone
regular/near-regular heuristic). -/
def suggestGammaAdjacency (spec : CompilerSpec) : Float :=
  let degs := (List.range spec.templateSize).map spec.hostDegree
  let maxDeg := degs.foldl max 0.0
  if maxDeg <= 1e-12 then 1.0 else 1.0 / maxDeg

/-- Suggested Laplacian hopping rate `γ = 1 / max_degree`. -/
def suggestGammaLaplacian (spec : CompilerSpec) : Float :=
  suggestGammaAdjacency spec

/-- Run a numerical CTQW scan on a `k × k` real symmetric quotient Hamiltonian
`hRows` from the normalized uniform host state `ψ₀[a] = √(|C_a| / N)`, returning
the best `(t, marked_prob)` over `[0, tMax]`. -/
def scanQuotientHamiltonian (cells : List (String × Nat × Nat)) (hostN : Nat)
    (hRows : List (List Float)) (tMax : Float) (rawSteps : Nat) : Float × Float :=
  let k := cells.length
  if k == 0 || hostN == 0 then (0.0, 0.0)
  else
    let steps := Nat.min (Nat.max rawSteps 1) 250
    let dt := tMax / steps.toFloat
    let H : Simulate.CMat := Array.ofFn (n := k) fun i =>
      Array.ofFn (n := k) fun j =>
        (((hRows[i.val]?).bind (·[j.val]?)).getD 0.0, 0.0)
    let nFloat := hostN.toFloat
    let psi0 : Array Simulate.C := Array.ofFn (n := k) fun i =>
      let sz := match cells[i.val]? with
        | some (_, _, csz) => csz.toFloat
        | none => 0.0
      ((sz / nFloat).sqrt, 0.0)
    let isMarked : Array Bool := Array.ofFn (n := k) fun i =>
      match cells[i.val]? with
      | some (lab, _, _) => lab.endsWith ":M"
      | none => false
    Id.run do
      let mut bestT := 0.0
      let mut bestP := 0.0
      for step in List.range (steps + 1) do
        let t := dt * step.toFloat
        let psi := Simulate.evolveState H t psi0
        let mut p := 0.0
        for idx in List.range k do
          if isMarked[idx]?.getD false then
            p := p + Simulate.cnormSq (psi[idx]?.getD Simulate.czero)
        if p > bestP then
          bestP := p
          bestT := t
      return (bestT, bestP)

/-- Numerical CTQW scan on the marked-cell adjacency search Hamiltonian
`H = -γ A_sym - P_M` via `Graphplay.Simulate`. -/
def numericScanCTQW (spec : CompilerSpec) : Float × Float :=
  let (labels, mat) := spec.markedAdjacencyQuotient
  let cells := spec.markedCells
  let γ := spec.scan.gammaAdjacency.getD (suggestGammaAdjacency spec)
  let k := labels.length
  let hMat := (List.range k).map fun i =>
    (List.range k).map fun j =>
      let aij := ((mat[i]?).bind (·[j]?)).getD 0.0
      let labi := (labels[i]?).getD ""
      let projI : Float := if labi.endsWith ":M" then 1.0 else 0.0
      let diag : Float := if i = j then -projI else 0.0
      diag - γ * aij
  let tMax := spec.scan.tMaxFactor * (spec.hostSize.toFloat).sqrt
  scanQuotientHamiltonian cells spec.hostSize hMat tMax spec.scan.steps

/-- Numerical CTQW scan on the marked-cell Laplacian search Hamiltonian
`H_L = γ (D_host - A_sym) - P_M` via `Graphplay.Simulate`. -/
def numericScanCTQWLaplacian (spec : CompilerSpec) : Float × Float :=
  let (labels, mat) := spec.markedAdjacencyQuotient
  let cells := spec.markedCells
  let γ := spec.scan.gammaLaplacian.getD (suggestGammaLaplacian spec)
  let k := labels.length
  let hMat := (List.range k).map fun i =>
    (List.range k).map fun j =>
      let aij := ((mat[i]?).bind (·[j]?)).getD 0.0
      let labi := (labels[i]?).getD ""
      let projI : Float := if labi.endsWith ":M" then 1.0 else 0.0
      let degI : Float := match cells[i]? with
        | some (_, srcIdx, _) => spec.hostDegree srcIdx
        | none => 0.0
      if i = j then γ * (degI - aij) - projI
      else -γ * aij
  let tMax := spec.scan.tMaxFactor * (spec.hostSize.toFloat).sqrt
  scanQuotientHamiltonian cells spec.hostSize hMat tMax spec.scan.steps

/-! ## Report rendering -/

/-- Render the `## Problem` section. -/
def renderProblem (p : ProblemDoc) : String :=
  let lines : List (String × Option String) :=
    [ ("domain", p.domain),
      ("task", p.task),
      ("encoding", p.encoding),
      ("compiler goal", p.compilerGoal),
      ("proof route", p.proofRoute) ]
  let kvs := lines.filterMap (fun (k, v) => v.map (fun s => s!"- {k}: {s}"))
  if kvs.isEmpty then ""
  else "## Problem\n\n" ++ String.intercalate "\n" kvs ++ "\n\n"

/-- Render the `## Host` section. -/
def renderHost (s : CompilerSpec) : String :=
  let n_template := s.templateSize
  let n_host := s.hostSize
  let edgeMass := Id.run do
    let mut acc : Float := 0.0
    for i in List.range n_template do
      for j in List.range n_template do
        if i < j then
          let w := ((s.templateAdj[i]?).bind (·[j]?)).getD 0.0
          let fi : Float := ((s.fibers[i]?).getD 0).toFloat
          let fj : Float := ((s.fibers[j]?).getD 0).toFloat
          acc := acc + w * fi * fj
    pure acc
  let fmtDict (xs : List (String × Nat)) : String :=
    "{" ++ String.intercalate ", "
      (xs.map (fun (k, v) => s!"'{k}': {v}")) ++ "}"
  String.intercalate "\n" [
    "## Host", "",
    s!"- template vertices: {n_template}",
    s!"- host vertices: {n_host}",
    s!"- weighted host edge mass: {fmtFloat edgeMass}",
    s!"- fibers: {fmtDict (s.vertices.zip s.fibers)}",
    s!"- marked counts: {fmtDict (s.vertices.zip s.marked)}",
    "" ]

/-- Render the `## Template Diagnostics` section. -/
def renderTemplateDiagnostics (s : CompilerSpec) : String :=
  let n := s.templateSize
  let degrees := (List.range n).map fun i =>
    (List.range n).foldl (init := 0.0) fun acc j =>
      acc + ((s.templateAdj[i]?).bind (·[j]?)).getD 0.0
  let regLine := match s.regularityCert with
    | some d => s!"True (degree {fmtFloat d.degree})"
    | none => "False"
  String.intercalate "\n" [
    "## Template Diagnostics", "",
    s!"- weighted degrees: {fmtVals degrees}",
    s!"- regular template: {regLine}",
    "" ]

/-- Render the `## Fiber Quotient` section. -/
def renderFiberQuotient (s : CompilerSpec) : String :=
  let n := s.templateSize
  let hostDegrees := (List.range n).map s.hostDegree
  let hostRegular :=
    if hostDegrees.length = 0 then "True"
    else
      let d0 := hostDegrees.headD 0.0
      let ok := hostDegrees.all (fun x => (x - d0).abs < 1e-9)
      if ok then "True" else "False"
  String.intercalate "\n" [
    "## Fiber Quotient", "",
    s!"- host weighted degrees by fiber: {fmtVals hostDegrees}",
    s!"- regular host: {hostRegular}",
    "",
    "Symmetrized adjacency quotient on uniform fiber states:", "",
    "```text",
    fmtMatrix s.adjacencyQuotient s.vertices,
    "```", "" ]

/-- Render the `## Marked Quotient` section. -/
def renderMarkedQuotient (s : CompilerSpec) : String :=
  let (labels, mat) := s.markedAdjacencyQuotient
  let cells := s.markedCells
  let cellDict := "{" ++
    String.intercalate ", " (cells.map (fun (l, _, sz) => s!"'{l}': {sz}")) ++ "}"
  let γscalar := s.scan.gammaAdjacency.getD (suggestGammaAdjacency s)
  let γLscalar := s.scan.gammaLaplacian.getD (suggestGammaLaplacian s)
  let (tA, pA) := numericScanCTQW s
  let (tL, pL) := numericScanCTQWLaplacian s
  let tMax := s.scan.tMaxFactor * (s.hostSize.toFloat).sqrt
  let hMat := (List.range labels.length).map fun i =>
    (List.range labels.length).map fun j =>
      let aij := ((mat[i]?).bind (·[j]?)).getD 0.0
      let labi := (labels[i]?).getD ""
      let projI : Float := if labi.endsWith ":M" then 1.0 else 0.0
      let diag : Float := if i = j then -projI else 0.0
      diag - γscalar * aij
  String.intercalate "\n" [
    "## Marked Quotient", "",
    s!"- cells: {cellDict}",
    s!"- adjacency gamma: {fmtFloat γscalar}",
    s!"- laplacian gamma: {fmtFloat γLscalar}",
    s!"- scan horizon: [0, {fmtFloat tMax}] ({Nat.min (Nat.max s.scan.steps 1) 250} sampled grid points)",
    s!"- best adjacency-CTQW marked probability: {fmtFloat pA} at t={fmtFloat tA}  (Float evaluation via Graphplay.Simulate)",
    s!"- best laplacian-CTQW marked probability: {fmtFloat pL} at t={fmtFloat tL}  (Float evaluation via Graphplay.Simulate)",
    "",
    "Marked-cell symmetrized adjacency quotient:", "",
    "```text",
    fmtMatrix mat labels,
    "```", "",
    "Marked-cell adjacency search Hamiltonian:", "",
    "```text",
    fmtMatrix hMat labels,
    "```", "" ]

/-- Top-level: render the complete report for a spec. -/
def renderReport (s : CompilerSpec) : String :=
  let header := s!"# Search Compiler Report: {s.name}\n\n"
  let problem := renderProblem s.problem
  let host := renderHost s
  let templateDiag := renderTemplateDiagnostics s
  let fiberQuot := renderFiberQuotient s
  let markedQuot := renderMarkedQuotient s
  header ++ problem ++ host ++ "\n" ++
    templateDiag ++ "\n" ++ fiberQuot ++ "\n" ++ markedQuot ++ "\n"

/-! ## Verification scope manifest -/

/-- Honest status tags separating upstream symbolic theorems in `Graphplay`
from runtime JSON/Float checks performed on the loaded spec. -/
inductive ClaimStatus where
  | upstreamTheorem   -- general mathematical theorem proved in Graphplay.Equitable / Search
  | runtimeConstruct  -- concrete quotient matrix constructed from the JSON spec
  | numericFloat      -- Float scaling-and-squaring CTQW evaluation via Graphplay.Simulate
deriving Repr

/-- Manifest of what the CLI evaluated versus what upstream Lean theorems guarantee. -/
def certificateManifest (_s : CompilerSpec) : List (String × ClaimStatus) :=
  [
    ("equitable.quotient_intertwining",       .upstreamTheorem),
    ("search.cellUniform_subspace_invariant", .upstreamTheorem),
    ("spec.fiberAdjacencyQuotient",           .runtimeConstruct),
    ("spec.markedAdjacencyQuotient",          .runtimeConstruct),
    ("scan.ctqwAdjacency.bestProbability",    .numericFloat),
    ("scan.ctqwLaplacian.bestProbability",    .numericFloat)
  ]

/-- Render the verification manifest as a Markdown bullet list. -/
def renderManifest (s : CompilerSpec) : String :=
  let statusStr : ClaimStatus → String
    | .upstreamTheorem => "upstream Lean theorem (Graphplay.Equitable / Graphplay.Search)"
    | .runtimeConstruct => "runtime quotient matrix constructed from input JSON"
    | .numericFloat => "Float numerical evaluation (Graphplay.Simulate)"
  let entries := (certificateManifest s).map (fun (n, st) =>
    s!"- `{n}`: {statusStr st}")
  "## Verification Scope Manifest\n\n" ++ String.intercalate "\n" entries ++ "\n"

end Toolkit
end Graphplay
