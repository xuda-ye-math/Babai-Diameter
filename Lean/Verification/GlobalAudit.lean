import Lean
import Cli
import BabaiDiameter.Main

/-! Independent statements of the external premise and the intended diameter claim.
The last assertion checks the full implication with the definitions expanded. -/

set_option autoImplicit false
namespace BabaiDiameter
universe u

def ClassificationLiteral : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    ∃ i : TauCeti.CFSGIndex, Nonempty (G ≃* i.Group)

theorem classification_literal_iff :
    TauCeti.ClassificationStatement.{0} ↔ ClassificationLiteral :=
  TauCeti.classificationStatement_iff

theorem literal_target :
    Target.{u} ↔ (ClassificationLiteral →
      ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
        ¬ IsMulCommutative G → ∀ S : Set G, Subgroup.closure S = ⊤ →
          ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log (⌈Real.log (Nat.card G : ℝ)⌉₊ : ℝ) ^ 2)) :=
  Iff.rfl

theorem alternating_input :
    ∃ c : ℕ, ∀ n : ℕ, 5 ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ → (SimpleGraph.mulCayley S).diam ≤ n ^ c :=
  alternating_polynomial

theorem explicit_diameter (cfsg : ClassificationLiteral) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → ∀ S : Set G, Subgroup.closure S = ⊤ →
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log (⌈Real.log (Nat.card G : ℝ)⌉₊ : ℝ) ^ 2) :=
  literal_target.mp main cfsg

#print TauCeti.ClassificationStatement
#print ClassificationLiteral
#print Target
#print scale
#print WordBound
#print QuasipolynomialDiameter
#print BabaiDiameter.main
#print BabaiDiameter.diameter
#print BabaiDiameter.words
#check explicit_diameter
#check classification_literal_iff
#check literal_target
#check quasipolynomial_iff_words
#check Diameter250.alternating_diameter_sharp
#check alternating_input
#check BGT.Gap.Power.simple_diameter
#check ClassicalDegree.carrier
#check Exceptional.families
#check Exceptional.Families.diameter

open Lean in
run_cmd do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let verify (n : Name) := do
    let axioms ← collectAxioms n
    for ax in axioms do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    pure axioms
  let focus := [``BabaiDiameter.main, ``BabaiDiameter.diameter, ``BabaiDiameter.words,
    ``BabaiDiameter.explicit_diameter, ``BabaiDiameter.classification_literal_iff,
    ``BabaiDiameter.literal_target, ``BabaiDiameter.alternating_input,
    ``Diameter250.alternating_diameter_sharp, ``BGT.Gap.Power.simple_diameter,
    ``BabaiDiameter.ClassicalDegree.carrier, ``BabaiDiameter.Exceptional.families]
  for n in focus do
    let some (.thmInfo _) := env.find? n
      | throwError "Missing theorem {n}"
    let axs ← verify n
    logInfo m!"{n} depends on axioms {axs.toList}"
  let mut seen : NameSet := {}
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
    if (`Mathlib).isPrefixOf mod then
      math := math + 1
      continue
    let own := (`BabaiDiameter).isPrefixOf mod
    if own then localModules := localModules + 1
    else externalModules := externalModules + 1
    for c in data.constants do
      let n := c.name
      if let .axiomInfo _ := c then
        throwError "Additional axiom {n} in {mod}"
      if seen.contains n then continue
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
  logInfo m!"Module coverage {localModules} local {externalModules} external {math} Mathlib"
  logInfo m!"Logical declarations {theorems} imported theorems ({localTheorems} local, including generated lemmas) and {definitions} other declarations"
  logInfo m!"Executable declarations outside the proof language {executable}"
  logInfo m!"Global dependency audit passed for {focus.length} named theorems."

end BabaiDiameter
