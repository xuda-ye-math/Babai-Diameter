import BabaiDiameter.LogLog.BridgeContract

/-! Build the consecutive segments and keep each subinterval within the common growth budget. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Road
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}

def Chain (N : Scale) (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (w : ℕ → E d) (m : ℕ) :=
  ∀ b < m, ∃ L : List (Step G d), Path N U (w b) (w (b+1)) L ∧
    log N.R ≤ pathCost L ∧ pathCost L ≤ log N.R+1

theorem cost {n : ℕ} (h : n ≤ 2*N.m) :
    (n:ℝ)*(log N.R+1) ≤ N.allowance := by
  have k : (n:ℝ) ≤ 2*(N.m:ℝ) := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right k (by linarith only [N.log_pos])

namespace Chain
variable {w : ℕ → E d} {m : ℕ} (h : Chain N U w m)
include h

theorem join {i j : ℕ} (ij : i ≤ j) (jm : j ≤ m) :
    ∃ L : List (Step G d), Path N U (w i) (w j) L ∧ pathCost L ≤ (j:ℝ)*(log N.R+1) := by
  induction j,ij using Nat.le_induction with
  | base =>
    exact ⟨[],.nil _,mul_nonneg (Nat.cast_nonneg _) (by linarith only [N.log_pos])⟩
  | succ j _ ih =>
    obtain ⟨K,p,b⟩ := ih (by omega)
    obtain ⟨L,q,_,c⟩ := h j jm
    refine ⟨K ++ L,p.append q,?_⟩
    rw [pathCost_append,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add b c

end Chain

theorem build (step : CanStep N U v) (n : ℕ) (hn : n ≤ 2*N.m) :
    ∃ w : ℕ → E d, w 0 = v ∧ Chain N U w n := by
  induction n with
  | zero => exact ⟨fun _ => v,rfl,fun b h => by omega⟩
  | succ n ih =>
    obtain ⟨w,h0,c⟩ := ih (by omega)
    obtain ⟨K,p,k⟩ := c.join (Nat.zero_le n) le_rfl
    rw [h0] at p
    have budget : pathCost K + (log N.R+1) ≤ N.allowance := by
      apply le_trans _ (cost hn)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add k le_rfl
    obtain ⟨l,hl⟩ := exists_nat_gt (log N.R/exp (-log N.R/100))
    obtain ⟨u,L,q,lo,hi⟩ := CanStep.reach step l N.log_pos
      ((div_lt_iff₀ (exp_pos _)).mp hl).le p budget
    refine ⟨Function.update w (n+1) u,by simpa using h0,?_⟩
    intro b hb
    rw [Function.update_of_ne (by omega : b ≠ n+1)]
    by_cases eq : b = n
    · subst b
      rw [Function.update_self]
      exact ⟨L,q,lo,hi⟩
    · rw [Function.update_of_ne (by omega : b+1 ≠ n+1)]
      exact c b (by omega)

end Road

end BabaiDiameter.LogLog.Bridge
