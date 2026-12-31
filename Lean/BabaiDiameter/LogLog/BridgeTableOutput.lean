import BabaiDiameter.LogLog.BridgeTableProduct

/-! The three-letter conjugates and their six-letter differences pass the next table. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

open scoped Classical Pointwise
open Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
variable (p : Road N U v f)

variable {i : ℕ} {F D : Finset G}

theorem word_error {l : ℝ} (hl : 0 ≤ l) {y : G}
    (hy : y ∈ ball (p.table i F 1) l) {b : ℕ} (ib : 2*i ≤ b) (hb : b < 2*N.m) :
    p.err b y ≤ l*tol N f i := by
  obtain ⟨w,e,h,rfl⟩ := (mem_ball_iff hl).mp hy
  apply le_trans _ (mul_le_mul_of_nonneg_right h (tol_nonneg _ _ _))
  clear h hy
  induction w with
  | nil => rw [List.prod_nil,p.err_one,List.length_nil,Nat.cast_zero,zero_mul]
  | cons x w ih =>
    rw [List.forall_mem_cons] at e
    have hx : x ∈ p.table i F 1 := e.1.elim id (fun h => by simpa using p.table_inv h)
    have b := (p.mem_table.mp hx).1 b ib hb
    rw [one_mul] at b
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (p.err_mul _ _ _).trans (add_le_add b (ih e.2))

omit [Fintype G] in
theorem three_letters {S : Finset G}
    {x y : G} (hx : x ∈ S) (hy : y ∈ S) : y⁻¹*x*y ∈ ball S 3 := by
  have i := subset_ball (S := S) (le_refl (1:ℝ))
  have j := mem_ball_mul zero_le_one zero_le_one (mem_ball_inv (i hy)) (i hx)
  rw [show (3:ℝ) = 1+1+1 by norm_num]
  exact mem_ball_mul (by norm_num : (0:ℝ) ≤ 1+1) zero_le_one j (i hy)

theorem six_letters {x y t : G} (hx : x ∈ p.table i F 1) (hy : y ∈ p.table i F 1)
    (ht : t ∈ p.table i F 1) :
    (t⁻¹*x*t)⁻¹*(y⁻¹*x*y) ∈ ball (p.table i F 1) 6 := by
  have h := mem_ball_mul (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 3)
    (mem_ball_inv (three_letters hx ht)) (three_letters hx hy)
  rw [show (3:ℝ)+3 = 6 by norm_num] at h
  exact h

theorem output_mem (fp : 0 < f) (one : 1 ∈ F)
    {g y : G} (hg : g ∈ ball (p.table i F 1) N.growth) (hy : y ∈ ball (p.table i F 1) 6)
    (move : ∀ a ∈ F, ‖U (a*g*y*(a*g)⁻¹) (p.z (i+1))-p.z (i+1)‖ ≤ trial N i / N.R^3) :
    g*y*g⁻¹ ∈ p.table (i+1) F (4/5) := by
  refine p.mem_table.mpr ⟨?_,?_⟩
  · intro b ib hb
    have h := p.temp_short one hg
    have sh : ‖U g (p.z i)-p.z i‖ ≤ N.R :=
      h.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans (growth_space N i))
    have a := p.word_error (by norm_num) hy (show 2*i ≤ b by omega) hb
    rw [tol_next]
    apply (p.err_conj i b (by omega) hb g y sh).trans
    linarith only [a,tol_slack N fp i,tol_nonneg N f i]
  · intro a ha
    rw [show a*(g*y*g⁻¹)*a⁻¹ = a*g*y*(a*g)⁻¹ by group]
    exact (move _ ha).trans (trial_next N i)

end BabaiDiameter.LogLog.Bridge.Road
