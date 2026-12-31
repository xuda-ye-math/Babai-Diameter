import BabaiDiameter.LogLog.QuantumOrderedLabels

/-! Restriction to a supporting subspace preserves the spectrum away
from zero. This removes the ambient dimension from the entropy costs. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Plateau

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B U : Matrix ι ι ℂ}

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {W : Matrix ι κ ℂ} {P E : Matrix ι ι ℂ} {d L : ℝ}

theorem lower (ha : State A) (dp : 1 ≤ d) (lp : 1 ≤ L) (cap : d*A.opNorm ≤ L) :
    log d - log L ≤ entropy A := by
  have p := zero_lt_one.trans_le dp
  have l := zero_lt_one.trans_le lp
  have da := ha.1.isHermitian.isDiagonalization
  have hi := da.le_smul_one_iff.mp
    ((ha.1.opNorm_le_iff_le_smul_one (by positivity : 0 ≤ L/d)).mp ((le_div_iff₀' p).mpr cap))
  have total := da.re_trace_eq
  rw [RCLike.re_to_complex,ha.re] at total
  rw [entropy_eq_sum da]
  conv_lhs => rw [← one_mul (log d - log L),total,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (da.posSemidef_iff.mp ha.1 i).eq_or_lt with h|h
  · rw [← h]; simp
  have e := log_le_log h (hi i)
  rw [log_div l.ne' p.ne'] at e
  rw [negMulLog_def]
  linarith only [mul_le_mul_of_nonneg_left e h.le]

theorem gram (V : Matrix ι κ ℂ) : entropy (V*Vᴴ) = entropy (Vᴴ*V) := by
  have h := entropy_eq_sum (isDiagonalization_singularValues_sq Vᴴ)
  rw [conjTranspose_conjTranspose] at h
  rw [h,entropy_eq_sum (isDiagonalization_singularValues_sq V)]
  exact sum_singularValues_conjTranspose V (fun t => negMulLog (t^2)) (by simp)

theorem iso_entropy (iso : Wᴴ*W = 1) {X : Matrix κ κ ℂ} (pos : X.PosSemidef) :
    entropy (W*X*Wᴴ) = entropy X := by
  have h := gram (W * X.sqrt)
  rw [conjTranspose_mul,conjTranspose_sqrt,← Matrix.mul_assoc _ X.sqrt Wᴴ,
    Matrix.mul_assoc W X.sqrt X.sqrt,pos.sqrt_mul_self,← Matrix.mul_assoc (X.sqrt*Wᴴ) W,
    Matrix.mul_assoc X.sqrt Wᴴ W,iso,Matrix.mul_one,pos.sqrt_mul_self] at h
  exact h

omit [DecidableEq ι] [DecidableEq κ] in
theorem compressed (ha : State A) (eq : W*Wᴴ*A = A) :
    State (Wᴴ*A*W) ∧ W*(Wᴴ*A*W)*Wᴴ = A := by
  have right := congrArg Matrix.conjTranspose eq
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ha.1.isHermitian.eq] at right
  refine ⟨⟨ha.1.conjTranspose_mul_mul_same _,?_⟩,?_⟩
  · rw [trace_mul_cycle,eq,ha.2]
  rw [← Matrix.mul_assoc W _ W,← Matrix.mul_assoc W Wᴴ,eq,Matrix.mul_assoc,right]

theorem upper (ha : State A) (proj : IsStarProjection E) (supp : E*A = A)
    (rank : (E.rank:ℝ) ≤ d) : entropy A ≤ log d := by
  obtain ⟨V,isom,image⟩ := proj.exists_isometry
  obtain ⟨s,eq⟩ := compressed (W:=V) ha (by rw [image,supp])
  have h := iso_entropy isom s.1
  rw [eq] at h
  have size : (Fintype.card (Fin E.rank):ℝ) ≤ d := by rwa [Fintype.card_fin]
  have bound := s.entropy_le.trans (log_le_log s.card_pos size)
  exact h.trans_le bound

omit [DecidableEq ι] in
theorem supports (proj : IsStarProjection P)
    (sub : LinearMap.range E.mulVecLin ≤ LinearMap.range P.mulVecLin) : P*E = E := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← mulVec_mulVec]
  exact proj.mem_range_iff.mp (sub ⟨v,rfl⟩)

omit [DecidableEq ι] in
theorem joint (E U : Matrix ι ι ℂ) :
    ∃ P : Matrix ι ι ℂ, IsStarProjection P ∧ P.rank ≤ E.rank + E.rank ∧
      P*E = E ∧ P*(U*E) = U*E := by
  let X := LinearMap.range E.mulVecLin
  let Y := LinearMap.range (U*E).mulVecLin
  obtain ⟨P,hp,h⟩ := exists_isProjection_range_eq (X ⊔ Y)
  refine ⟨P,hp,?_,supports hp (h ▸ le_sup_left),supports hp (h ▸ le_sup_right)⟩
  rw [Matrix.rank,h]
  have k := Submodule.finrank_sup_add_finrank_inf_eq X Y
  exact (Nat.le.intro k).trans (Nat.add_le_add_left (rank_mul_le_right U E) E.rank)

end Plateau
end BabaiDiameter.LogLog.Quantum
