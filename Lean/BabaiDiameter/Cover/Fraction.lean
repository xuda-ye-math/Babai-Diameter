import BabaiDiameter.Caps.Subset
import BabaiDiameter.Radial.Hitting
import BabaiDiameter.HS.Translate
import BabaiDiameter.HS.Moment
import BabaiDiameter.Testing.Order
import BabaiDiameter.Posterior.Reveal
import BabaiDiameter.Conjugacy.Shift

/-! A coefficient witness provides many conjugates with almost the same magnitude. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Real Finset Moments
variable {α : Type*} {s : Scale} {t : ℝ}

theorem good_fraction (tp : exp (-(2*s.W)) ≤ t) {A : Finset α}
    (a : A.Nonempty) {f : α → ℂ} (bd : ∀ y ∈ A, ‖f y‖ ≤ 1)
    (large : (1-s.ζ)*t ≤ ‖cx (unifOn A a) f‖) :
    ∃ E ⊆ A, s.ζ*exp (-(2*s.W))*A.card ≤ E.card ∧
      ∀ y ∈ E, (1-2*s.ζ)*t ≤ ‖f y‖ := by
  classical
  let P := fun y => (1-2*s.ζ)*t ≤ ‖f y‖
  let μ := unifOn A a
  have pos := (exp_pos _).trans_le tp
  have nn : 0 ≤ (1-2*s.ζ)*t :=
    mul_nonneg (by linarith only [s.zs]) pos.le
  have e : μ.ex (fun y => ‖f y‖) ≤ μ.ex
      (fun y => (1-2*s.ζ)*t + if P y then 1 else 0) := by
    apply μ.ex_mono_support
    rw [show μ.support = A from support_unifOn _ _]
    intro y hy
    split
    · exact (bd y hy).trans (le_add_of_nonneg_left nn)
    · next h => rw [add_zero]; exact (not_le.mp h).le
  rw [Law.ex_add,Law.ex_const,← μ.pr_eq P] at e
  have count : s.ζ*exp (-(2*s.W)) ≤ μ.pr P := by
    linarith only [e,large.trans (cx_norm μ f),mul_le_mul_of_nonneg_left tp s.zp.le]
  rw [show μ = unifOn A a from rfl,pr_unifOn] at count
  exact ⟨A.filter P,filter_subset _ _,(le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr a))).mp count,
    fun _ hy => (mem_filter.mp hy).2⟩

end BabaiDiameter.Testing
