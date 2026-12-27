import BabaiDiameter.Walk.Flow

/-! The endpoint information controls the change in the log potential. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Finset

theorem weighted_entropy_bound {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) :
    p * (log c - log p) ≤ c - p := by
  rcases hp.eq_or_lt with eq|lt
  · rw [← eq,zero_mul,sub_zero]
    exact hc.le
  have h := log_le_sub_one_of_pos (div_pos hc lt)
  rw [log_div hc.ne' lt.ne'] at h
  have k := mul_le_mul_of_nonneg_left h hp
  rwa [mul_sub p (c/p),mul_div_cancel₀ _ lt.ne',mul_one] at k

theorem information_ordered {x y : ℝ} (hy : 0 < y) (hle : y ≤ x) :
    (x - y)^2 ≤ (x-y) * (log x - log y) * (x+y) := by
  have hx := hy.trans_le hle
  have le : x-y ≤ (log x - log y) * (x+y) := by
    have u := weighted_entropy_bound hx.le hy
    have v := mul_nonneg (sub_nonneg.mpr (log_le_log hy hle)) hy.le
    linarith only [u,v]
  rw [sq,mul_assoc (x-y)]
  exact mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hle)

theorem information_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x ↔ 0 < y) :
    (x-y)^2 ≤ (x-y) * (log x - log y) * (x+y) := by
  rcases hx.eq_or_lt with x0|xp
  · have y0 := hy.antisymm (le_of_not_gt (fun lt => (hs.mpr lt).ne x0))
    simp [← x0,← y0]
  rcases le_total y x with h|h
  · exact information_ordered (hs.mp xp) h
  · linarith only [information_ordered xp h]

theorem information_nonneg (x y : ℝ) (hs : 0 < x ↔ 0 < y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (x-y) * (log x - log y) := by
  rcases hx.eq_or_lt with x0|xp
  · have y0 := hy.antisymm (le_of_not_gt (fun lt => (hs.mpr lt).ne x0))
    simp [← x0,← y0]
  rcases le_total y x with h|h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log (hs.mp xp) h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (log_le_log xp h))

namespace Tilt
variable {G : Type*} [Group G] [Fintype G] {a B : ℝ} {σ τ : Law G}
  (T : Tilt σ τ a B)

noncomputable def score (g : G) := log (T.potential g) - log (T.base.mass g)

theorem score_origin : 0 ≤ T.score 1 := by
  rw [score,T.potential_one,log_one]
  exact sub_nonneg.mpr (Real.log_nonpos (T.base.mass_nonneg _) (T.base.mass_le_one _))

theorem score_le {g : G} (hp : 0 < τ.mass g) : T.score g ≤ 2*B - log (τ.mass g) := by
  have bs : 0 < T.base.mass g := pos_of_mul_pos_right (hp.trans_le (T.cap g)) (exp_pos B).le
  have op : 0 < T.occupation g :=
    (add_pos_of_nonneg_of_pos (sum_nonneg fun s _ => T.edge_nonneg g s) hp).trans_eq (T.outgoing g)
  have hs := pos_of_mul_pos_right op (mul_nonneg T.positive.le bs.le)
  have le := log_le_log hp (T.cap g)
  change log (τ.mass g) ≤ log (exp B * T.base.mass g) at le
  rw [log_mul (exp_pos B).ne' bs.ne',log_exp] at le
  unfold score
  linarith only [le,log_le_iff_le_exp hs |>.mpr (T.potential_le g)]

theorem score_change :
    τ.ex T.score - T.score 1 ≤ 2*B + log (Fintype.card G) := by
  let c := (Fintype.card G : ℝ)⁻¹
  have pc : 0 < c := by unfold c; positivity
  have u : τ.ex (fun g => T.score g - (2*B + log (Fintype.card G))) ≤
      ∑ g, (c - τ.mass g) := by
    rw [Law.ex_eq_sum_mass]
    refine sum_le_sum fun g _ => ?_
    rcases (τ.mass_nonneg g).eq_or_lt with z|p
    · rw [← z,zero_mul,sub_zero]
      exact pc.le
    apply le_trans _ (weighted_entropy_bound p.le pc)
    apply mul_le_mul_of_nonneg_left _ p.le
    rw [show log c = - log (Fintype.card G) by exact log_inv _]
    linarith only [T.score_le p]
  have cn : (Fintype.card G:ℝ) ≠ 0 := by positivity
  rw [Law.ex_sub,Law.ex_const,sum_sub_distrib,Law.sum_mass,sum_const,card_univ,nsmul_eq_mul,
    show (Fintype.card G:ℝ) * c = 1 from mul_inv_cancel₀ cn] at u
  linarith only [T.score_origin,u]

end Tilt
end BabaiDiameter
