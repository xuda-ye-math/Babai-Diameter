import BabaiDiameter.Detection.Permutations
import BabaiDiameter.Detection.Subgroup

/-! The undetected product has lifts in both kernels after a second restriction. -/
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

theorem column_factors (w : Columns.Common V s (Length.stretch X) D χ E R)
    {H : Subgroup G} {g : H →* (∀ i, T i)} [Group.IsSolvable g.ker]
    {U : Finset H} (sub : ∀ x ∈ U, Fixed V s (Length.stretch X) π 10 x.val)
    (a : ∀ z, ∃ x ∈ U, g x = z) :
    ∃ B : Set ι, Visible (fun i : (Bᶜ : Set ι) => T i)
      (Lifts.second U (fun x => w.action h x.val)).range
      (Length.total X) (fun u => u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ 1)) ∧
    ∀ z ∈ block T B, ∃ x : H, Fixed V s (Length.stretch X) π 20 x.val ∧
      w.action h x.val = 1 ∧ g x = z := by
  have := h.finite_target w.small
  have o := fixed_image sub
  have ok {x} (m : x ∈ ball U (Length.stretch X^10)) :=
    short_fixed h o (projected (pow_nonneg h.chart.Ypos.le 10) m)
  obtain ⟨B,v,l⟩ := split na r (smaller small H) (exact_restrict (w.exactOn h o)) a
    (column_size h w) (test:=fun u => u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ 1))
    (fun _ m => changed p h w (Fixed.mono h.toSystem.toAction (ok m) (by decide)))
  refine ⟨B,v,fun z hz => ?_⟩
  obtain ⟨x,hx,u,t⟩ := l z hz
  exact ⟨x,ok hx,t,u⟩

end BabaiDiameter.Detection
