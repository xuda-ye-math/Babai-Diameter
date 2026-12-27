import BabaiDiameter.Blocks.Intertwine

/-! Conjugation carries adjacent columns to adjacent rows at a stable threshold. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement
variable {L : Subgroup G} {d : G → I → ℂ} {i j : I} {k : ℕ}

namespace Spectra
variable (h : Spectra V s Y L M d) (r : StableAt V s Y L d k)
include h r

theorem reflexive (i : I) : edge V s Y L d k i i := by
  intro x _
  rw [sub_self,norm_zero]
  exact (positive h.toChart.one 210).le.trans (h.toChart.low (Nat.le_succ_of_le r.bound))

theorem fixed (p : Within V s Y 90 y) (c : ∀ x ∈ tests V s Y L k, x*y=y*x)
    (kept : tiny Y 90 < ‖M y i j‖) : edge V s Y L d k i j := by
  intro x hx
  have m : Within V s Y 120 x :=
    h.toChart.mono (V.mono (h.toChart.fit (Nat.le_succ_of_le r.bound)) hx.2) (by decide)
  exact (h.match_entry p hx.1 m hx.1 m (c _ hx) kept).trans
    ((tiny_le h.toChart.one (by decide : 210 ≤ 240)).trans
      (h.toChart.low (Nat.le_succ_of_le r.bound)))

theorem transport [L.Normal] (p : Within V s Y 90 y) {a b : I}
    (ki : tiny Y 90 < ‖M y i a‖) (kj : tiny Y 90 < ‖M y j b‖)
    (t : edge V s Y L d k a b) : edge V s Y L d k i j := by
  intro x hx
  have z := h.toChart.conjugate p hx
  have m : Within V s Y 120 x :=
    h.toChart.mono (V.mono (h.toChart.fit (Nat.le_succ_of_le r.bound)) hx.2) (by decide)
  have n : Within V s Y 120 (y⁻¹*x*y) :=
    h.toChart.mono (V.mono (h.toChart.fit (Nat.succ_le_succ r.bound)) z.2) (by decide)
  have eq : x*y = y*(y⁻¹*x*y) := by group
  have q := h.match_entry p hx.1 m z.1 n eq ki
  have u := h.match_entry p hx.1 m z.1 n eq kj
  rw [norm_sub_rev] at u
  have v := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add q (r.step a b t _ z))
  apply ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add v u)).trans
  unfold threshold
  rw [Nat.cast_succ]
  linarith only [absorb h.toChart.one h.toChart.two (by decide : 230 < 240)]

end Spectra

end BabaiDiameter.Blocks
