import BabaiDiameter.LogLog.BridgeAnchorDerivative

/-! Cutoff weights on orbit labels, with uniform mass along the orbit. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

def χ (h : G) (x : E d) := max (1-2*‖x-s.U h s.w‖/s.N.T) 0

def mass (x : E d) := ∑ h, s.χ h x

section Cutoff
omit [Fintype G]

theorem χ_nonneg (h : G) (x : E d) : 0 ≤ s.χ h x := le_max_right _ _

theorem χ_le (h : G) (x : E d) : s.χ h x ≤ 1 :=
  max_le (sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) s.N.Tp.le))
    zero_le_one

theorem χ_support {h : G} {x : E d} (hx : s.χ h x ≠ 0) : ‖x-s.U h s.w‖ ≤ s.N.T/2 := by
  have k := lt_of_le_of_ne (s.χ_nonneg h x) (Ne.symm hx)
  rw [χ, lt_max_iff, or_iff_left (lt_irrefl _), sub_pos, div_lt_iff₀ s.N.Tp] at k
  linarith only [k]

theorem χ_lower {h : G} (hh : h ∈ s.S) : 1/2 ≤ s.χ h s.w := by
  apply le_trans _ (le_max_left _ _)
  rw [le_sub_comm, div_le_iff₀ s.N.Tp, norm_sub_rev]
  linarith only [s.small h hh, s.N.tiny]

theorem χ_dist (h : G) (x y : E d) : |s.χ h x-s.χ h y| ≤ 2*‖x-y‖ := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos s.N.Tp,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_self (by positivity) s.N.T_one).trans
  have k := abs_norm_sub_norm_le (y-s.U h s.w) (x-s.U h s.w)
  rw [sub_sub_sub_cancel_right,norm_sub_rev y x] at k
  exact mul_le_mul_of_nonneg_left k (by norm_num)

theorem χ_translate (g h : G) (x : E d) : s.χ (g*h) (s.U g x) = s.χ h x := by
  rw [χ,χ,s.U_mul,← map_sub,LinearIsometryEquiv.norm_map]

end Cutoff

theorem mass_translate (g : G) (x : E d) : s.mass (s.U g x) = s.mass x := by
  symm
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => (s.χ_translate g h x).symm)

theorem mass_lower : (s.S.card:ℝ)/2 ≤ s.mass s.w := by
  have h := (Finset.sum_le_sum (fun i hi => s.χ_lower (h:=i) hi)).trans
    (Finset.sum_le_univ_sum_of_nonneg (fun i => s.χ_nonneg i s.w))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at h
  exact h

theorem mass_positive : 0 < s.mass s.w := (half_pos s.orbit.pos).trans_le s.mass_lower

end Frame

end BabaiDiameter.LogLog.Bridge
