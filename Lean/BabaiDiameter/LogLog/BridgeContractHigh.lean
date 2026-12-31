import BabaiDiameter.LogLog.BridgeContractSecond

/-! Sum the losses from both changes of law and all intermediate column tests. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem Scale.total_loss (N : Scale) {f k : ℝ} (hk : k ≤ N.R^(0.002:ℝ))
    (h : N.R^4 < f) : 2*N.loss k f + k*N.loss 1 f ≤ f/N.R^2 := by
  let d := f/N.R^4
  have d1 : 1 ≤ d := (one_le_div (pow_pos N.Rp _)).mpr h.le
  have l : log 2 ≤ (1:ℝ) := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have rd : d ≤ N.R*d := le_mul_of_one_le_left (zero_le_one.trans d1) N.R1
  have m : k*d ≤ N.R*d := mul_le_mul_of_nonneg_right (N.count_le hk) (zero_le_one.trans d1)
  have b : k*log 2 ≤ N.R*d :=
    mul_le_mul (N.count_le hk) (l.trans d1) (log_nonneg (by norm_num)) N.Rp.le
  have s : 6*(N.R*d) ≤ f/N.R^2 := by
    rw [mul_left_comm,show d = f/N.R^4 by rfl]
    have p := (pow_pos N.Rp 4).trans h
    exact (mul_le_mul_of_nonneg_left
      (N.room_gain (by decide : 3+1 ≤ 4) (by linarith only [N.R_large] : 6 ≤ N.R) p.le)
      N.Rp.le).trans (N.room_gain (by decide) le_rfl p.le)
  rw [loss,loss,div_eq_mul_inv k,one_div,tau,inv_div]
  change 2*(k*d+log 2)+k*(d+log 2) ≤ _
  linarith only [s,m,b,l,d1,rd]

namespace Contract
open Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w z : E d} {L M : List (Step G d)}
  {f r : ℝ}
  {F Y : Finset G} {x : G}

theorem high (p : Path N U v w L) (q : Path N U w z M)
    (lp : pathCost L ≤ N.allowance) (lq : pathCost M ≤ N.allowance)
    (large : N.J ≤ f) (h : N.R^4 < f) (rp : 0 < r) (hi : r ≤ N.R^(0.335:ℝ))
    (fk : (F.card:ℝ) ≤ N.R^(0.002:ℝ)) (ne : Y.Nonempty)
    (size : log ((ball Y N.columnLength).card:ℝ) ≤ 2*f)
    (a : Tests N U v L M f r F x Y) :
    ∃ H : Finset G, H ⊆ Y ∧ H.Nonempty ∧ log (Y.card:ℝ)-f/N.R^2 ≤ log (H.card:ℝ) ∧
      Tight N U z r F x H := by
  obtain ⟨A,sub,an,al,c⟩ := first p lp large rp hi fk ne a
  obtain ⟨B,b,bn,bl,diam⟩ := many_columns q lq large rp size a A an sub c
  obtain ⟨H,hh,hn,hl,fin⟩ := second p q lp lq large rp hi fk a B bn (b.trans sub) diam
  exact ⟨H,hh.trans (b.trans sub),hn,by linarith only [al,bl,hl,N.total_loss fk h],fin⟩

end Contract

end BabaiDiameter.LogLog.Bridge
