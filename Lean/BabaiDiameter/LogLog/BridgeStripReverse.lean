import BabaiDiameter.LogLog.BridgeStripBasis

/-! Each regularized factor is positive and the adjoint product runs in reverse order. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

variable {N : Scale} {L : List (ℝ × (E d →L[ℝ] E d))}

theorem good_diag {ε : ℝ} (good : GoodDerivative N ε A) :
    ∃ q : Diag A, ∀ i, 0 ≤ q.val i := by
  obtain ⟨he,_,T,pos,_,eq⟩ := good
  let b := diagonalize pos.isSymmetric
  have nn (i : Fin d) : 0 ≤ b.val i := by
    have h := pos.inner_nonneg_right (b.b i)
    rw [b.eig, real_inner_smul_right, b.b.inner_eq_ite, ite_eq_left rfl, mul_one] at h
    exact h
  let v (i : Fin d) := ((1+ε)*b.val i)/(b.val i+ε)
  have step (i : Fin d) : A (b.b i) = v i • b.b i := by
    have h := eq (b.b i)
    rw [b.eig, ← add_smul, map_smul, smul_smul] at h
    have p := add_pos_of_nonneg_of_pos (nn i) he
    rw [← inv_smul_smul₀ p.ne' (A (b.b i)), h, smul_smul]
    unfold v
    rw [div_eq_inv_mul]
  exact ⟨⟨b.b,v,step⟩, fun i =>
    div_nonneg (mul_nonneg (by positivity) (nn i)) (add_nonneg (nn i) he.le)⟩

theorem forward_append (L K : List (ℝ × (E d →L[ℝ] E d))) :
    forward (L ++ K) = (forward K).comp (forward L) := by
  induction L with
  | nil => rw [List.nil_append,forward,comp_id]
  | cons q L ih =>
    rcases q with ⟨ε,B⟩
    rw [List.cons_append,forward,forward,ih,comp_assoc]

theorem forward_reverse (good : ∀ q ∈ L, GoodDerivative N q.1 q.2) :
    forward L.reverse = adjoint (forward L) := by
  induction L with
  | nil => rw [List.reverse_nil,forward,adjoint_id]
  | cons q L ih =>
    rcases q with ⟨ε,B⟩
    obtain ⟨b,_⟩ := good_diag (A:=B) (good (ε,B) (List.mem_cons_self ..))
    have tail : ∀ q ∈ L, GoodDerivative N q.1 q.2 :=
      fun q h => good q (List.mem_cons_of_mem _ h)
    rw [List.reverse_cons,forward_append,ih tail,forward,forward,forward,id_comp,
      adjoint_comp,b.selfadjoint]

theorem adjoint_rank (good : ∀ q ∈ L, GoodDerivative N q.1 q.2)
    (budget : log N.R ≤ (L.map Prod.fst).sum) (W : Submodule ℝ (E d))
    (bound : ∀ x ∈ W, ‖x‖ ≤ N.R^200 * ‖adjoint (forward L) x‖) :
    (Module.finrank ℝ W : ℝ) * log N.R ≤ exp 600 * N.J := by
  let b := stdOrthonormalBasis ℝ W
  let U := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have rev : ∀ q ∈ L.reverse, GoodDerivative N q.1 q.2 :=
    fun q h => good q (List.mem_reverse.mp h)
  apply rank_limit N L.reverse rev (by rw [List.map_reverse,List.sum_reverse]; exact budget) _ U
  intro x
  rw [forward_reverse good]
  have h := bound (U x) (b.repr.symm x).property
  rw [LinearIsometry.norm_map] at h
  exact h

end Strip

end BabaiDiameter.LogLog.Bridge
