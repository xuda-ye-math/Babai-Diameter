import BabaiDiameter.Conjugacy.Schur

/-! The only loss on the diagonal is the probability of collision. -/
set_option autoImplicit false
namespace BabaiDiameter.Conjugacy
open Matrix Finset Moments
variable {G : Type*} [Group G] {I : Type*} [Fintype I] {α β : Type*}

noncomputable def collision (q : Law α) := (q.prod q).pr (fun p => p.1 = p.2)

theorem collision_eq (q : Law α) : collision q = q.ex q.mass := by
  rw [collision,Law.pr_prod']
  rfl

noncomputable def moment (q : Law α) (v : α → I → ℂ) (j : ℕ) :=
  (q.prod q).ex fun p => ‖ip (v p.1) (v p.2)‖^j

namespace Data
variable {d : Data G} {v : G → I → ℂ} {L D t : ℝ}

structure Control (d : Data G) (v : G → I → ℂ) (L D t : ℝ) : Prop where
  unit : ∀ a ∈ d.A, l2Norm (v a) = 1
  nn : 0 ≤ L
  diag : d.N 1 ≤ D
  off : ∀ a ∈ d.A, ∀ b ∈ d.A, a ≠ b → d.N (a⁻¹*b) ≤ L
  test : ∀ a ∈ d.A, ∀ b ∈ d.A, a ≠ b → 1/2 ≤ d.N (a⁻¹*b) → ‖ip (v a) (v b)‖ ≤ t

theorem Control.point [DecidableEq G] (h : d.Control v L D t)
    {a b : G} (ha : a ∈ d.A) (hb : b ∈ d.A) (m : ℕ) :
    d.N (a⁻¹*b) * ‖ip (v a) (v b)‖^(2*m) ≤
      L*t^(2*m) + ‖ip (v a) (v b)‖^(2*m)/2 + if a=b then D else 0 := by
  have pos := mul_nonneg h.nn (Even.pow_nonneg (even_two_mul m) t)
  by_cases eq : a=b
  · subst b
    simp only [inv_mul_cancel,ip_self,h.unit a ha,one_pow,Complex.ofReal_one,
      norm_one,mul_one,ite_true]
    linarith only [h.diag,pos]
  rw [ite_eq_right_iff.mpr fun e => (eq e).elim,add_zero]
  rcases le_total (1/2) (d.N (a⁻¹*b)) with test | small
  · exact le_add_of_le_of_nonneg (mul_le_mul (h.off a ha b hb eq)
      (pow_le_pow_left₀ (norm_nonneg _) (h.test a ha b hb eq test) _)
      (by positivity) h.nn) (by positivity)
  · apply le_add_of_nonneg_of_le pos
    linarith only [mul_le_mul_of_nonneg_right small
      (pow_nonneg (norm_nonneg (ip (v a) (v b))) (2*m))]

theorem Control.bound (h : d.Control v L D t) {q : Law G} (hq : q.support ⊆ d.A)
    (m : ℕ) : moment q v (2*m) ≤ 2*(L*t^(2*m) + D*collision q) := by
  classical
  have est := (d.schur hq v m).trans ((q.prod q).ex_mono_support
    (fun p hp => h.point (hq (Law.mem_support_prod.mp hp).1)
      (hq (Law.mem_support_prod.mp hp).2) m))
  rw [Law.ex_add,Law.ex_add,Law.ex_const,Law.ex_div_const,Law.ex_ite] at est
  unfold moment collision
  linarith only [est]

theorem Control.average (h : d.Control v L D t) {ρ : Law β} {q : β → Law G}
    (hq : ∀ z ∈ ρ.support, (q z).support ⊆ d.A) (m : ℕ) :
    ρ.ex (fun z => moment (q z) v (2*m)) ≤
      2*(L*t^(2*m) + D*ρ.ex (fun z => collision (q z))) := by
  apply le_trans (ρ.ex_mono_support (fun z hz => h.bound (hq z hz) m))
  rw [Law.ex_const_mul,Law.ex_add,Law.ex_const,Law.ex_const_mul]

end Data
end BabaiDiameter.Conjugacy
