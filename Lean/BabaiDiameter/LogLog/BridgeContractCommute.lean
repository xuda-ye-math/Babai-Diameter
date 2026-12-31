import BabaiDiameter.LogLog.BridgeContractLow

/-! A small commutator estimate and its propagation to the next endpoint. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Contract
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w z : E d} {L M : List (Step G d)}
  {f r : ℝ}

omit [Fintype G] in
theorem norm_compare {x y a b : E d} {s t : ℝ} (h : ‖x-a‖ ≤ s)
    (k : ‖y-b‖ ≤ s) (m : ‖a-b‖ ≤ t) : ‖x-y‖ ≤ t + 2*s := by
  have u := norm_sub_le_norm_sub_add_norm_sub x a y
  have v := norm_sub_le_norm_sub_add_norm_sub a b y
  rw [norm_sub_rev b y] at v
  linarith only [h,k,m,u,v]

omit [Fintype G] in
theorem low_linear {C D : E d →L[ℝ] E d} (h : f ≤ N.R^4) {a c : G}
    (ha : Ready U v C D r (√f/N.R^80) a) (hc : Ready U v C D r (√f/N.R^80) c) :
    ‖C (δ U v (a*c))-C (δ U v (c*a))‖ ≤ 2*(r/N.R^8) := by
  let T := fun g => C.comp (U g).toContinuousLinearMap-C
  have b (g k : G) (hg : Ready U v C D r (√f/N.R^80) g) (hk : ‖δ U v k‖ ≤ r) :
      ‖T g (δ U v k)‖ ≤ r/N.R^8 := by
    have z : ‖T g‖ ≤ 1/N.R^8 := (norm_le_sqrt_hs2 _).trans (hg.right.trans (N.low_error h))
    exact ((T g).le_opNorm _).trans ((mul_le_mul z hk (norm_nonneg _)
      (div_nonneg zero_le_one (pow_nonneg N.Rp.le _))).trans_eq
      (by rw [mul_comm,←mul_div_assoc,mul_one]))
  have e : C (δ U v (a*c))-C (δ U v (c*a)) = T a (δ U v c)-T c (δ U v a) := by
    unfold T
    rw [δ_mul,δ_mul,map_add,map_add,sub_apply,sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change _ = (C (U a (δ U v c))-C (δ U v c))-(C (U c (δ U v a))-C (δ U v a))
    abel
  rw [e,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (b a c ha hc.1) (b c a hc ha.1))

theorem low_conjugate (p : Path N U v w L) (q : Path N U w z M)
    (lp : pathCost L ≤ N.allowance) (lq : pathCost M ≤ N.allowance)
    (large : N.J ≤ f) (h : f ≤ N.R^4) (rp : 0 < r) (hi : r ≤ N.R^(0.335:ℝ))
    {a c : G} {D : E d →L[ℝ] E d}
    (ha : Ready U v (forward (L.map Step.data)) D r (√f/N.R^80) a)
    (hc : Ready U v (forward (L.map Step.data)) D r (√f/N.R^80) c) :
    ‖δ U z (c⁻¹*a*c)-δ U z a‖ ≤ 6*(r/N.R^7) := by
  have ac := low_increment p lp large h rp hi (a*c)
    ((δ_mul_le U v a c).trans ((add_le_add ha.1 hc.1).trans_eq (two_mul r).symm))
  have ca := low_increment p lp large h rp hi (c*a)
    ((δ_mul_le U v c a).trans ((add_le_add hc.1 ha.1).trans_eq (two_mul r).symm))
  have b := norm_compare ac ca (low_linear h ha hc)
  rw [← δ_diff U z,show a⁻¹*(c⁻¹*a*c) = (c*a)⁻¹*(a*c) by group]
  apply (q.displacement_le lq _).trans
  change N.growth * ‖δ U w ((c*a)⁻¹*(a*c))‖ ≤ _
  rw [δ_diff]
  apply (mul_le_mul_of_nonneg_left b N.growth_pos.le).trans
  linarith only [N.room_gain (by decide : 7+1 ≤ 8) N.growth_le rp.le]

end Contract

end BabaiDiameter.LogLog.Bridge
