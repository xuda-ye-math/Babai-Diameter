import BabaiDiameter.Detection.Restriction
import BabaiDiameter.Sections.Singleton

/-! Perfect factors are represented by deep words in the detected group. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch

open Sections
variable {ι : Type*} {T : ι → Type*} [∀ i, Group (T i)]
  [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {A : Subgroup L} {m : ℕ}

/-- An element is supported on a factor after taking the specified derived term. -/
def Active (δ : A →* (∀ i, T i)) (m : ℕ) (i : ι) (u : A) : Prop :=
  u ∈ Layers.term ((factor T i).comap δ) m ∧ u ≠ 1

structure Visible (T : ι → Type*) [∀ i, Group (T i)] (A : Subgroup L)
    (m : ℕ) (test : L → Prop) : Prop where
  data : ∃ δ : A →* (∀ i, T i), Function.Surjective δ ∧ Layers.term δ.ker m = ⊥ ∧
    ∀ i, ∃ u : A, Active δ m i u ∧ test u.val

end BabaiDiameter.Detection
