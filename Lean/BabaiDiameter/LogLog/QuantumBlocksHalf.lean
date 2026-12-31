import BabaiDiameter.LogLog.QuantumBlocksMasks

/-! Thresholding the compression of the support projection at one half.
This gives a rank budget and a squared loss estimate at the same time. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

namespace Cluster

variable {I J K A : Type} {m d : ℝ}

variable [Fintype I] [DecidableEq I] {ρ P B Q : Matrix I I ℂ}

theorem support_root (st : State ρ) :
    ∃ P : Matrix I I ℂ, IsStarProjection P ∧ P.rank = ρ.rank ∧ P*CFC.sqrt ρ = CFC.sqrt ρ := by
  let f (x : ℝ) := if x = 0 then (0:ℝ) else 1
  let h := st.1.isHermitian.isDiagonalization
  let t := h.cfc f
  have eq : CFC.sqrt ρ = cfc Real.sqrt ρ := st.1.sqrt_eq_cfc
  refine ⟨cfc f ρ,t.isProjection_iff.mpr ?_,?_,?_⟩
  · intro i
    unfold f
    split <;> simp
  · rw [t.rank_eq,h.rank_eq]
    simp [f]
  rw [eq,(t.mul (h.cfc Real.sqrt)).eq,(h.cfc Real.sqrt).eq]
  congr 3
  funext i
  unfold f
  split <;> simp_all

theorem half_projection {X : Matrix I I ℂ} (pos : X.PosSemidef) (high : X ≤ 1) :
    ∃ Q : Matrix I I ℂ, IsStarProjection Q ∧ (Q.rank:ℝ) ≤ 2*X.trace.re ∧
      1-Q ≤ (2:ℝ) • (1-X) := by
  let f (x : ℝ) := if 1/2 ≤ x then (1:ℝ) else 0
  have h := pos.isHermitian.isDiagonalization
  have o := isDiagonalization_one h.1
  have z := h.posSemidef_iff.mp pos
  have u := (h.le_iff o).mp high
  have t := h.cfc f
  have p : IsStarProjection (cfc f X) := by
    apply t.isProjection_iff.mpr
    intro i
    unfold f
    split <;> simp
  refine ⟨cfc f X,p,?_,?_⟩
  · rw [← Complex.natCast_re,← p.trace_eq_rank,← RCLike.re_to_complex,
      ← RCLike.re_to_complex,t.re_trace_eq,h.re_trace_eq,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold f
    split <;> linarith [z i]
  apply ((o.sub t).le_iff ((o.sub h).smul 2)).mpr
  intro i
  unfold f
  split <;> linarith [u i]

omit [DecidableEq I] in
theorem proj_sq (proj : IsStarProjection P) (X : Matrix I I ℂ) :
    (P*X).frobeniusNorm^2 = (trace (X*Xᴴ*P)).re := by
  rw [frobeniusNorm_sq_eq_re_trace,RCLike.re_to_complex,conjTranspose_mul,
    proj.isHermitian.eq,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ P P,proj.mul_self,
    trace_mul_cycle]

theorem loss (hp : IsStarProjection P) (hb : IsStarProjection B) (hq : IsStarProjection Q)
    (le : 1-Q ≤ (2:ℝ) • (1-B*P*B)) (R : Matrix I I ℂ) (eq : P*R = R) :
    ((1-Q)*B*R).frobeniusNorm^2 ≤ 2*(B*R-R*B).frobeniusNorm^2 := by
  let X := B*R
  have tr : trace (X*Xᴴ*(1-B*P*B)) = trace (X*Xᴴ*(1-P)) := by
    have xb : Xᴴ*B = Xᴴ := by
      unfold X
      rw [conjTranspose_mul,hb.isHermitian.eq,Matrix.mul_assoc,hb.mul_self]
    have bx : B*X = X := by unfold X; rw [← Matrix.mul_assoc,hb.mul_self]
    rw [Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,
      ← Matrix.mul_assoc _ (B*P),← Matrix.mul_assoc _ B P,
      Matrix.mul_assoc X Xᴴ B,xb,trace_mul_cycle _ P B,← Matrix.mul_assoc B X Xᴴ,bx]
  have bound := (posSemidef_self_mul_conjTranspose X).re_trace_mul_le_of_le le
  rw [Matrix.mul_smul,trace_smul,RCLike.re_to_complex,RCLike.re_to_complex,tr,
    Complex.smul_re,smul_eq_mul,← proj_sq hq.one_sub,← proj_sq hp.one_sub] at bound
  rw [Matrix.mul_assoc]
  apply bound.trans
  have t : (1-P)*X = (1-P)*(B*R-R*B) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc _ R B,Matrix.sub_mul _ _ R,Matrix.one_mul,
      eq,sub_self,Matrix.zero_mul,sub_zero]
  rw [t]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (frobeniusNorm_nonneg _)
  exact (frobeniusNorm_mul_le_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (frobeniusNorm_nonneg _) hp.one_sub.opNorm_le_one)

end Cluster
end BabaiDiameter.LogLog.Quantum
