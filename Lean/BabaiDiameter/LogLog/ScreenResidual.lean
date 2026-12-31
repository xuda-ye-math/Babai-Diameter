import BabaiDiameter.LogLog.ScreenMix
import BabaiDiameter.Compare.Back

/-! Removing a positive contraction and normalizing the remaining matrix vector. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen
open Matrix Real HS
open scoped ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] {v A : Matrix I I ℂ} {α t : ℝ}

private theorem remove_op (ac : A.opNorm ≤ 1) (v : Matrix I I ℂ) :
    (v - Aᴴ*(A*v)).opNorm ≤ v.opNorm := by
  classical
  have h := (opNorm_le_iff_conjTranspose_mul_self_le zero_le_one).mp ac
  rw [one_pow,one_smul,Matrix.le_iff] at h
  have bound := h.opNorm_le_one
    (by rw [sub_sub_cancel]; exact posSemidef_conjTranspose_mul_self _)
  simpa only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] using opNorm_mul_le_right bound v

private theorem residual_coeff {M : Matrix I I ℂ} (mc : M.opNorm ≤ 1)
    (tp : 0 < t) (upper : (A*v).frobeniusNorm^2 ≤ (3/2)*t)
    (zsmall : (Aᴴ*(A*v)).frobeniusNorm^2 ≤ (A*v).frobeniusNorm^2)
    (base : ‖pair v (M*v)‖ ≤ t) (left : (A*(M*v)).frobeniusNorm^2 ≤ 2*t)
    (right : (A*(Mᴴ*v)).frobeniusNorm^2 ≤ 2*t) :
    ‖pair (v - Aᴴ*(A*v)) (M*(v - Aᴴ*(A*v)))‖ ≤ 10*t := by
  let z := Aᴴ*(A*v)
  have cross (W : Matrix I I ℂ) (h : (A*(W*v)).frobeniusNorm^2 ≤ 2*t) :
      ‖pair z (W*v)‖ ≤ 2*t := by
    unfold z
    rw [pair_adj,conjTranspose_conjTranspose]
    apply (pair_le _ _).trans
    nlinarith only [tp,upper,h,sq_nonneg ((A*v).frobeniusNorm-(A*(W*v)).frobeniusNorm)]
  have rev : ‖pair v (M*z)‖ ≤ 2*t := by
    rw [pair_swap,Complex.norm_conj,pair_adj]
    exact cross Mᴴ right
  have last : ‖pair z (M*z)‖ ≤ (3/2)*t := by
    apply (pair_le _ _).trans
    refine (mul_le_mul_of_nonneg_left (contract mc z) (frobeniusNorm_nonneg z)).trans ?_
    rw [← sq]
    exact zsmall.trans upper
  change ‖pair (v-z) (M*(v-z))‖ ≤ _
  rw [Matrix.mul_sub,sub_pair,pair_sub,pair_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
  linarith only [tp,base,cross M left,rev,last]

private theorem residual_test {B : Matrix I I ℂ} (bc : B.opNorm ≤ 1)
    (tp : 0 < t) (upper : (A*v).frobeniusNorm^2 ≤ (3/2)*t)
    (zsmall : (Aᴴ*(A*v)).frobeniusNorm^2 ≤ (A*v).frobeniusNorm^2)
    (test : (B*v).frobeniusNorm^2 ≤ 2*t) :
    (B*(v - Aᴴ*(A*v))).frobeniusNorm^2 ≤ 10*t ∧
    (B*(v - Aᴴ*(A*v))).frobeniusNorm^2 ≤ 2*((A*v).frobeniusNorm^2+
      (B*v).frobeniusNorm^2-2*dot (Aᴴ*(A*v)) (Bᴴ*(B*v))) := by
  let z := Aᴴ*(A*v)
  have small : (B*z).frobeniusNorm^2 ≤ (A*v).frobeniusNorm^2 :=
    (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (contract bc z) 2).trans zsmall
  rw [Matrix.mul_sub]
  constructor
  · apply (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (frobeniusNorm_sub_le _ _) 2).trans
    nlinarith only [tp,upper,test,small,sq_nonneg ((B*v).frobeniusNorm-(B*z).frobeniusNorm)]
  · have sharp : (B*v-B*z).frobeniusNorm^2 ≤ (A*v).frobeniusNorm^2+
        (B*v).frobeniusNorm^2-2*dot z (Bᴴ*(B*v)) := by
      rw [HS.sub_sq,dot_swap,dot_adj]
      linarith only [small]
    exact sharp.trans (le_mul_of_one_le_left ((sq_nonneg _).trans sharp) (by norm_num))

theorem residual (av : v.frobeniusNorm = 1) (ac : A.opNorm ≤ 1)
    (ap : 0 < α) (_as : α ≤ 1) (tp : 0 < t)
    (gap : (A*v).frobeniusNorm^2 ≤ 1-α/2)
    (upper : (A*v).frobeniusNorm^2 ≤ (3/2)*t) :
    let c := α^2/4
    ∃ u : Matrix I I ℂ, u.frobeniusNorm = 1 ∧ u.opNorm^2 ≤ v.opNorm^2/c ∧
      u.opNorm^2 ≤ (1+3*t/c)*v.opNorm^2 ∧
      (∀ M : Matrix I I ℂ, M.opNorm ≤ 1 → ‖pair v (M*v)‖ ≤ t →
        (A*(M*v)).frobeniusNorm^2 ≤ 2*t → (A*(Mᴴ*v)).frobeniusNorm^2 ≤ 2*t →
        ‖pair u (M*u)‖ ≤ 10*t/c) ∧
      ∀ B : Matrix I I ℂ, B.opNorm ≤ 1 → (B*v).frobeniusNorm^2 ≤ 2*t →
        (B*u).frobeniusNorm^2 ≤ 10*t/c ∧
        c*(B*u).frobeniusNorm^2 ≤ 2*((A*v).frobeniusNorm^2+(B*v).frobeniusNorm^2-
          2*dot (Aᴴ*(A*v)) (Bᴴ*(B*v))) := by
  intro c
  let r := v - Aᴴ*(A*v)
  let n := r.frobeniusNorm
  have zsmall : (Aᴴ*(A*v)).frobeniusNorm^2 ≤ (A*v).frobeniusNorm^2 :=
    pow_le_pow_left₀ (frobeniusNorm_nonneg _) (contract ((opNorm_conjTranspose A).trans_le ac) _) 2
  have lower : α/2 ≤ n := by
    have e := dot_le v r
    rw [av,one_mul] at e
    apply le_trans _ e
    unfold r
    rw [dot_sub,dot_self,av,← dot_adj,dot_self]
    linarith only [gap]
  have np : 0 < n := (half_pos ap).trans_le lower
  have cp : 0 < c := by unfold c; positivity
  have cn : c ≤ n^2 := by
    simpa only [c,div_pow,show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (by positivity) lower 2
  have survival : 1 ≤ n^2+3*t := by
    unfold n r
    rw [HS.sub_sq,av,← dot_adj,dot_self]
    linarith only [upper,sq_nonneg (Aᴴ*(A*v)).frobeniusNorm]
  let u := n⁻¹ • r
  have eq : r = n • u := (smul_inv_smul₀ np.ne' r).symm
  have op : n^2*u.opNorm^2 ≤ v.opNorm^2 := by
    rw [← mul_pow,← abs_of_pos np,← opNorm_real_smul,← eq]
    exact pow_le_pow_left₀ (opNorm_nonneg _) (remove_op ac v) 2
  have cost : u.opNorm^2 ≤ v.opNorm^2/c :=
    (le_div_iff₀' cp).mpr ((mul_le_mul_of_nonneg_right cn (sq_nonneg _)).trans op)
  refine ⟨u,?_,cost,?_,?_,?_⟩
  · unfold u
    rw [frobeniusNorm_real_smul,abs_of_pos (inv_pos.mpr np)]
    exact inv_mul_cancel₀ np.ne'
  · calc
      _ ≤ (n^2+3*t)*u.opNorm^2 := le_mul_of_one_le_left (sq_nonneg _) survival
      _ ≤ v.opNorm^2+3*t*(v.opNorm^2/c) := by
        rw [add_mul]
        exact add_le_add op (mul_le_mul_of_nonneg_left cost (by positivity))
      _ = _ := by ring
  · intro M mc base left right
    apply (le_div_iff₀' cp).mpr
    apply (mul_le_mul_of_nonneg_right cn (norm_nonneg _)).trans
    have h : ‖pair r (M*r)‖ ≤ 10*t := residual_coeff mc tp upper zsmall base left right
    rw [eq,pair,Matrix.mul_smul,conjTranspose_smul,star_trivial,Matrix.smul_mul,
      Matrix.mul_smul,trace_smul,trace_smul,smul_smul,norm_smul,
      Real.norm_of_nonneg (mul_nonneg np.le np.le),← sq] at h
    exact h
  · intro B bc test
    have h := residual_test bc tp upper zsmall test
    have scale : c*(B*u).frobeniusNorm^2 ≤ (B*r).frobeniusNorm^2 := by
      rw [eq,Matrix.mul_smul B n u,frobeniusNorm_real_smul n,abs_of_pos np,mul_pow]
      exact mul_le_mul_of_nonneg_right cn (sq_nonneg _)
    exact ⟨(le_div_iff₀' cp).mpr (scale.trans h.1),scale.trans h.2⟩

end BabaiDiameter.LogLog.Screen
