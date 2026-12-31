import Lean
import Cli
import BabaiDiameter.Main

/-!
The classification hypothesis and the diameter conclusion are restated independently.
The checks below trace the proof terms from the public statements, compare the
imported modules with the source tree and inspect transitive axiom dependencies.
-/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real
universe u

def ClassificationLiteral : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    ∃ i : TauCeti.CFSGIndex, Nonempty (G ≃* i.Group)

theorem classification_literal_iff :
    TauCeti.ClassificationStatement.{0} ↔ ClassificationLiteral :=
  TauCeti.classificationStatement_iff

theorem literal_target :
    LogLogTarget.{u} ↔ (ClassificationLiteral →
      ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
        ¬ IsMulCommutative G → ∀ S : Set G, Subgroup.closure S = ⊤ →
          let X : ℝ := (⌈log (Nat.card G : ℝ)⌉₊ : ℝ)
          ((SimpleGraph.mulCayley S).diam : ℝ) ≤ exp (C * (log X * log (log X)))) :=
  Iff.rfl

theorem alternating_input :
    ∃ c : ℕ, ∀ n : ℕ, 5 ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ → (SimpleGraph.mulCayley S).diam ≤ n ^ c :=
  alternating_polynomial

theorem explicit_diameter (cfsg : ClassificationLiteral) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → ∀ S : Set G, Subgroup.closure S = ⊤ →
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ exp
          (C * log (⌈log (Nat.card G : ℝ)⌉₊ : ℝ) * log (log (⌈log (Nat.card G : ℝ)⌉₊ : ℝ))) := by
  simp only [mul_assoc]
  exact literal_target.mp main cfsg

/-- The maximum is attained, the scale is in range, and the same constant
works for the power and logarithmic bounds and for each explicit word. -/
theorem explicit_witnesses (cfsg : ClassificationLiteral) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G →
      let X : ℝ := (⌈log (Nat.card G : ℝ)⌉₊ : ℝ)
      3 ≤ X ∧ 0 < log (log X) ∧
      ∃ T : Set G, Subgroup.closure T = ⊤ ∧
        ((SimpleGraph.mulCayley T).diam : ℝ) ≤ X ^ (C * log (log X)) ∧
        ∀ S : Set G, Subgroup.closure S = ⊤ →
          0 < (SimpleGraph.mulCayley S).diam ∧
          (SimpleGraph.mulCayley S).diam ≤ (SimpleGraph.mulCayley T).diam ∧
          log ((SimpleGraph.mulCayley S).diam : ℝ) ≤ C * log X * log (log X) ∧
          ∀ g : G, ∃ w : List G, (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧
            (w.length : ℝ) ≤ X ^ (C * log (log X)) ∧ w.prod = g := by
  obtain ⟨C,pos,bound⟩ := theorem_one.{u} cfsg
  refine ⟨C,pos,?_⟩
  intro G _ _ _ na
  obtain ⟨T,gen,attain⟩ := maximum_attained G
  refine ⟨le_scale na,loglog_pos (le_scale na),T,gen,?_,?_⟩
  · rw [attain]
    exact (bound G na T gen).2.1
  intro S generates
  obtain ⟨maximal,_,logarithmic,witness⟩ := bound G na S generates
  rw [attain]
  exact ⟨Nat.cast_pos.mp (diam_range generates).1,Nat.cast_le.mp maximal,logarithmic,witness⟩

#print TauCeti.ClassificationStatement
#print ClassificationLiteral
#print LogLogTarget
#print LogLogDiameter
#print UniformAt
#print DiameterAt
#print scale
#print height
#print maximumDiameter
#print WordBound
#print main
#check classification_literal_iff
#check literal_target
#check explicit_diameter
#check explicit_witnesses
#check proposition_one
#check theorem_one
#check diameter
#check power
#check log_diameter
#check max_diameter
#check words
#check diameter_iff_words
#check diameter_iff_power_words
#check diameter_iff_log
#check diameter_iff_power
#check uniform_iff_maximum
#check maximum_attained
#check diameter_iff_indexed
#check Diameter250.alternating_diameter_sharp
#check alternating_input
#check BGT.Gap.Power.simple_diameter
#check BGT.Gap.Power.endpoint_diameter
#check ClassicalDegree.carrier
#check Exceptional.families
#check Exceptional.Families.lie
#check estimates
#check uniform

open Lean in
run_cmd do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let verify (n : Name) := do
    let axs ← collectAxioms n
    for ax in axs do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    pure axs
  let endpoints := [
    ``BabaiDiameter.LogLog.main, ``BabaiDiameter.LogLog.diameter,
    ``BabaiDiameter.LogLog.proposition_one, ``BabaiDiameter.LogLog.theorem_one,
    ``BabaiDiameter.LogLog.log_diameter, ``BabaiDiameter.LogLog.power,
    ``BabaiDiameter.LogLog.max_diameter, ``BabaiDiameter.LogLog.words,
    ``BabaiDiameter.LogLog.diameter_iff_indexed, ``BabaiDiameter.LogLog.maximum_attained]
  let milestones := [
    ``BabaiDiameter.alternating_polynomial, ``Diameter250.alternating_diameter_sharp,
    ``BGT.Gap.Power.endpoint_diameter, ``BGT.Gap.Power.simple_diameter,
    ``BabaiDiameter.classified, ``BabaiDiameter.nonabelian_cases,
    ``BabaiDiameter.ClassicalDegree.carrier, ``BabaiDiameter.Exceptional.families,
    ``BabaiDiameter.Exceptional.Families.lie, ``BabaiDiameter.LogLog.estimates,
    ``BabaiDiameter.LogLog.Mother.exists_model, ``BabaiDiameter.LogLog.Low.resolve,
    ``BabaiDiameter.LogLog.Bridge.resolve, ``BabaiDiameter.LogLog.successor,
    ``BabaiDiameter.LogLog.Bill.eliminate, ``BabaiDiameter.LogLog.Scales.impossible,
    ``BabaiDiameter.LogLog.no_counterexample, ``BabaiDiameter.LogLog.funded,
    ``BabaiDiameter.LogLog.indexed, ``BabaiDiameter.LogLog.uniform]
  let interfaces := [
    ``BabaiDiameter.LogLog.classification_literal_iff, ``BabaiDiameter.LogLog.literal_target,
    ``BabaiDiameter.LogLog.alternating_input, ``BabaiDiameter.LogLog.explicit_diameter,
    ``BabaiDiameter.LogLog.explicit_witnesses,
    ``BabaiDiameter.LogLog.diameter_iff_words, ``BabaiDiameter.LogLog.diameter_iff_power_words,
    ``BabaiDiameter.LogLog.diameter_iff_log, ``BabaiDiameter.LogLog.diameter_iff_power,
    ``BabaiDiameter.LogLog.uniform_iff_maximum]
  let focus := endpoints ++ milestones ++ interfaces
  let mut checked : NameSet := {}
  for n in focus do
    if checked.contains n then throwError "Duplicate focus theorem {n}"
    checked := checked.insert n
    let some (.thmInfo _) := env.find? n
      | throwError "Missing theorem {n}"
    let axs ← verify n
    logInfo m!"{n} depends on axioms {axs.toList}"
  -- Traverse bodies and types, stopping at the external library boundary.
  let traceProofs (starts : List Name) := do
    let mut remaining := starts
    let mut names : NameSet := {}
    let mut owners : NameSet := {}
    repeat
      let n :: tail := remaining | break
      remaining := tail
      if names.contains n then continue
      names := names.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`BabaiDiameter).isPrefixOf mod do continue
      owners := owners.insert mod
      let some c := env.find? n | throwError "Missing proof dependency {n}"
      for d in c.getUsedConstantsAsSet do remaining := d :: remaining
    return (names, owners)
  let (used, mainModules) ← traceProofs [``BabaiDiameter.LogLog.main]
  let (expanded, _) ← traceProofs [``BabaiDiameter.LogLog.theorem_one]
  for n in milestones do
    unless used.contains n && expanded.contains n do throwError "Main or expanded proof misses {n}"
  let (_, publicModules) ← traceProofs endpoints
  logInfo m!"Main proof uses all {milestones.length} required results across {mainModules.size} local modules"
  -- Enumerate the source names again inside Lean, independently of the compiler driver.
  let mathRoot : System.FilePath := ".lake/packages/mathlib"
  let top := mathRoot / "Mathlib.lean"
  unless ← top.pathExists do throwError "Missing Mathlib module"
  let mut sources : NameSet := {}
  sources := sources.insert `Mathlib
  let directories : List (System.FilePath × ℕ) :=
    [("BabaiDiameter",0), ("External",2), (mathRoot / "Mathlib",mathRoot.components.length)]
  for (dir, skip) in directories do
    for path in ← dir.walkDir do
      unless path.extension == some "lean" do continue
      let parts := (path.withExtension "").components.drop skip
      let n := parts.foldl Name.str Name.anonymous
      if sources.contains n then throwError "Duplicate source {n}"
      sources := sources.insert n
  let mut seen : NameSet := {}
  let mut shared : NameSet := {}
  let mut modules : NameSet := {}
  let mut math : ℕ := 0
  let mut localModules : ℕ := 0
  let mut externalModules : ℕ := 0
  let mut theorems : ℕ := 0
  let mut localTheorems : ℕ := 0
  let mut definitions : ℕ := 0
  let mut executable : ℕ := 0
  unless env.header.moduleNames.size == env.header.moduleData.size do
    throwError "Missing module metadata"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains mod then throwError "Repeated import {mod}"
    modules := modules.insert mod
    if [`Lean, `Init, `Std, `Lake].any (fun n => n.isPrefixOf mod) then continue
    unless sources.contains mod do throwError "Missing source for {mod}"
    sources := sources.erase mod
    let own := (`BabaiDiameter).isPrefixOf mod
    if own then
      unless publicModules.contains mod do throwError "Module outside the public proofs {mod}"
      localModules := localModules + 1
    else if (`Mathlib).isPrefixOf mod then
      math := math + 1
    else
      externalModules := externalModules + 1
    unless data.constNames.size == data.constants.size do throwError "Missing declarations in {mod}"
    let mut inModule : NameSet := {}
    for c in data.constants, name in data.constNames do
      let n := c.name
      unless n == name do throwError "Wrong constant name in {mod}"
      if inModule.contains n then throwError "Repeated declaration {n} in {mod}"
      inModule := inModule.insert n
      if let .axiomInfo _ := c then throwError "Additional axiom {n} in {mod}"
      if seen.contains n then
        shared := shared.insert n
        continue
      seen := seen.insert n
      if let .thmInfo _ := c then
        theorems := theorems + 1
        if own then localTheorems := localTheorems + 1
      else if c.isUnsafe then
        executable := executable + 1
        continue
      else
        definitions := definitions + 1
      discard <| verify n
  for n in sources do throwError "Source outside the import closure {n}"
  -- Lean may generate the same equation or congruence theorem in several
  -- modules. Check every occurrence, including bodies other than the one
  -- chosen by the environment. Count a logical theorem name only once.
  let mut occurrences : ℕ := 0
  let mut dependencies : NameSet := {}
  for data in env.header.moduleData do
    for c in data.constants do
      unless shared.contains c.name do continue
      let .thmInfo a := c | throwError "Conflicting declaration {c.name}"
      let some (.thmInfo b) := env.find? a.name | throwError "Missing theorem {a.name}"
      unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
        throwError "Conflicting theorem signatures for {a.name}"
      occurrences := occurrences + 1
      for n in c.getUsedConstantsAsSet do dependencies := dependencies.insert n
  for n in dependencies do
    unless (env.find? n).isSome do throwError "Missing theorem dependency {n}"
    discard <| verify n
  logInfo m!"Verified {occurrences} proof bodies for {shared.size} theorem names shared across modules"
  logInfo m!"Module coverage {localModules} local {externalModules} external {math} Mathlib"
  logInfo m!"Checked imported module names against sources and all {localModules} local modules against public proof terms"
  logInfo m!"Logical declarations {theorems} imported theorems ({localTheorems} local, including generated lemmas) and {definitions} other declarations"
  logInfo m!"Executable declarations outside the proof language {executable}"
  logInfo m!"Global dependency audit passed for {focus.length} named theorems."

end BabaiDiameter.LogLog
