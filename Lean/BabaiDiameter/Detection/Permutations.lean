import BabaiDiameter.Detection.Mass
import BabaiDiameter.Detection.Limits
import BabaiDiameter.Detection.Subproduct

/-! The first detected subproduct has uniformly large moved weight. -/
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
  {f : G →* (∀ i, T i)} [Finite G] [Group.IsSolvable f.ker]
variable {I J : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {e : I → J} {D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {E R : Set G} [DecidableEq J]

variable [Fintype J] {b : ℝ} (r : Regime k X) (na : ∀ i, ¬ IsMulCommutative (T i))
  (h : Columns.Setting V s (Length.stretch X) D M e π χ)
  (p : Lower V s (Length.stretch X) M b) (small : log (Nat.card G) ≤ X)
include h r na p small

theorem permutation_factors (sub : S ⊆ V.sets s) (a : ∀ z, ∃ x ∈ S, f x = z) :
    ∃ A : Set ι, Visible (fun i : (Aᶜ : Set ι) => T i) (Lifts.second S π).range
      (Length.total X) (fun u => u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ j)) ∧
    ∃ R : Finset (Detection.above f A), (∀ z, ∃ x ∈ R, projectTo f A x = z) ∧
      ∀ x ∈ R, Fixed V s (Length.stretch X) π 10 x.val := by
  have rad {x} (m : x ∈ ball S (Length.stretch X^10)) :
      Within V s (Length.stretch X) 10 x := by
    have u := V.words h.chart.start (pow_nonneg h.chart.Ypos.le 10) sub m
    rw [mul_comm] at u
    exact u
  obtain ⟨A,v,l⟩ := split na r small (h.toSystem.toAction.exactOn sub) a (perm_size h)
    (test:=fun u => u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ j))
    (fun _ m => moved p h (h.chart.mono (rad m) (by decide)))
  refine ⟨A,v,hidden _ ?_⟩
  intro z hz
  obtain ⟨x,hx,u,t⟩ := l z hz
  exact ⟨x,⟨rad hx,t⟩,u⟩

end BabaiDiameter.Detection
