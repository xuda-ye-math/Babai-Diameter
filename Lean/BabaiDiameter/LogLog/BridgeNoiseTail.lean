import BabaiDiameter.LogLog.BridgeOrbitNoise

/-! The good observation has a small exceptional probability already
at scale sixteen. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Orbit
variable {G : Type} [Group G] {d : ℕ} (s : Orbit G d)

theorem card_le (into : s.Cover) : s.S.card ≤ Fintype.card ↥s.D := by
  rw [Fintype.card_coe]
  exact Finset.card_le_card (s.S_subset into)

theorem D_pos (into : s.Cover) : 0 < (s.D.card:ℝ) := by
  exact_mod_cast s.hn.trans_le (Finset.card_le_card (s.S_subset into))

theorem count_eq (into : s.Cover) : countLog ↥s.D s.S.card = s.J := by
  rw [countLog,Fintype.card_coe,log_div (s.D_pos into).ne' s.pos.ne',← s.J_eq]

theorem card_eq (into : s.Cover) : (s.D.card:ℝ) = s.S.card * exp s.J := by
  rw [s.J_eq,exp_sub,exp_log (s.D_pos into),exp_log s.pos,mul_div_cancel₀ _ s.pos.ne']

theorem Z_nonneg (into : s.Cover) (z : E d) : 0 ≤ s.ZNoise z :=
  W_nonneg s.points s.hn (s.card_le into) z

theorem Z_integrable (into : s.Cover) : Integrable s.ZNoise (stdGaussian (E d)) :=
  W_integrable s.points s.hn (s.card_le into)

theorem Z_mean (into : s.Cover) : (∫ z, s.ZNoise z ∂stdGaussian (E d)) ≤ 4*s.J := by
  rw [← s.count_eq into]
  exact W_mean s.points s.hn (s.card_le into) (by rw [s.count_eq into]; exact s.J_lower)

def good := {z | s.ZNoise z ≤ s.J*s.R}

theorem good_measurable : MeasurableSet s.good := by
  have hm : Measurable s.ZNoise := by
    unfold ZNoise W pairWeight direction
    fun_prop
  exact measurableSet_le hm measurable_const

theorem Z_tail (into : s.Cover) :
    (stdGaussian (E d)).real s.goodᶜ ≤ exp (-s.J*s.R/2) := by
  let n := s.S.card
  have h := s.card_le into
  have k := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun z => (pairWeight_pos s.points s.hn h z).le)
    (pairWeight_int s.points n) (exp (s.J*s.R))
  have sub : s.goodᶜ ⊆ {z | exp (s.J*s.R) ≤ pairWeight s.points n z} := by
    intro z hz
    have b : s.J*s.R < s.ZNoise z := lt_of_not_ge hz
    exact (exp_le_exp.mpr b.le).trans_eq (W_exp s.points s.hn h z)
  have b := pairWeight_budget s.points s.hn h (by rw [s.count_eq into]; exact s.J_lower)
  rw [s.count_eq into] at b
  apply (measureReal_mono sub).trans
  apply (mul_le_mul_iff_right₀ (exp_pos (s.J*s.R))).mp
  apply (k.trans b).trans
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left s.R_lower s.Jp.le,s.Jp]

end Orbit

end BabaiDiameter.LogLog.Bridge
