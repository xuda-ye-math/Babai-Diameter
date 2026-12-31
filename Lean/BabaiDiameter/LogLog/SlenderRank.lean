import BabaiDiameter.Tensor.Rank
import Shared.LinearAlgebra.Binomial
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! A rank bound for a matrix with small off-diagonal entries. The entrywise
power acts on a symmetric tensor space. A principal submatrix one dimension
larger than the rank would be strictly diagonally dominant. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset
open scoped Classical

namespace Slender
variable {Y : Type} [Fintype Y]

private theorem power (D : Matrix Y Y ℂ) (n : ℕ) :
    (Tensor.power D n).rank ≤ (D.rank+n-1).choose n := by
  let E := LinearMap.range D.mulVecLin
  let B := Module.finBasis ℂ E
  let v (y : Y) : E := ⟨D.col y,Pi.single y 1,by rw [mulVecLin_apply,mulVec_single_one]⟩
  let a (x : Y) (i : Fin D.rank) := (B i).val x
  let b (y : Y) (i : Fin D.rank) := B.repr (v y) i
  have expansion (x y : Y) : D x y = ∑ i, a x i * b y i := by
    have h := congrArg Subtype.val (B.sum_repr (v y))
    rw [Submodule.coe_sum] at h
    have e := congrFun h x
    rw [Finset.sum_apply] at e
    refine e.symm.trans (sum_congr rfl ?_)
    intro i _
    rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_comm]
  simpa only [Fintype.card_fin] using Tensor.rank (K:=D) (a:=a) (b:=b) expansion n

private theorem full (D : Matrix Y Y ℂ) {n : ℕ} {W : ℝ}
    (diag : ∀ y, 1/2 ≤ ‖D y y‖)
    (other : ∀ y z, y ≠ z → ‖D y z‖ ≤ 1/W^30)
    (small : ((Tensor.power D n).rank:ℝ)*(1/W^30)^n < (1/2:ℝ)^n) :
    Fintype.card Y ≤ (Tensor.power D n).rank := by
  let P := Tensor.power D n
  by_contra! bad
  let L := Fin (P.rank+1)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=L) (β:=Y)
    ((Fintype.card_fin _).le.trans bad)
  have det : (P.submatrix e e).det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    have d : (1/2:ℝ)^n ≤ ‖P (e i) (e i)‖ := by
      rw [show P (e i) (e i) = D (e i) (e i)^n from rfl,norm_pow]
      exact pow_le_pow_left₀ (by norm_num) (diag _) _
    refine lt_of_le_of_lt ?_ (small.trans_le d)
    have bound (j : L) (hj : j ∈ univ.erase i) :
        ‖P.submatrix e e i j‖ ≤ (1/W^30)^n := by
      change ‖D (e i) (e j)^n‖ ≤ _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (other _ _ (e.injective.ne (ne_of_mem_erase hj).symm)) _
    simpa only [nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,L,
      Fintype.card_fin,Nat.add_sub_cancel] using
      sum_le_card_nsmul (univ.erase i) _ _ bound
  have rank := rank_submatrix_le P e e
  rw [rank_of_det_ne_zero det] at rank
  exact (Nat.not_succ_le_self _) ((Fintype.card_fin _).symm.le.trans rank)

private theorem cost {W f : ℝ} {d n : ℕ} (large : 100 ≤ W) (np : 0 < (n:ℝ))
    (dim : (d:ℝ) ≤ 2*f) (lower : f/W^25 ≤ n) :
    ((d+n-1).choose n:ℝ) ≤ (W^26)^n := by
  have wp : 1 ≤ W := by linarith only [large]
  have pos := zero_lt_one.trans_le wp
  have cap : ((d+n-1:ℕ):ℝ) ≤ d+(n:ℝ) := by exact_mod_cast Nat.sub_le (d+n) 1
  have low := (div_le_iff₀ (by positivity : 0 < W^25)).mp lower
  have nle := le_mul_of_one_le_right np.le (one_le_pow₀ (n:=25) wp)
  refine (Nat.choose_le_exp_mul_div_pow _ _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [div_le_iff₀ np,pow_succ W 25]
  have u := mul_le_mul exp_one_lt_three.le cap (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
  have w := mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ (n:ℝ)*W^25)
  linarith only [u,dim,low,nle,w,np]

private theorem bound (D : Matrix Y Y ℂ) {W f : ℝ} {n : ℕ} (large : 100 ≤ W) (fp : 0 < f)
    (lo : f/W^25 ≤ n)
    (rank : (D.rank:ℝ) ≤ 2*f) (diag : ∀ y, 1/2 ≤ ‖D y y‖)
    (other : ∀ y z, y ≠ z → ‖D y z‖ ≤ 1/W^30) :
    (Fintype.card Y:ℝ) ≤ (W^26)^n := by
  have wp : 1 ≤ W := by linarith only [large]
  have pos := zero_lt_one.trans_le wp
  have np : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) lo
  have nr := (Nat.cast_le.mpr (power D n)).trans (cost large np rank lo)
  refine (Nat.cast_le.mpr (full D diag other ?_)).trans nr
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right nr (by positivity : 0 ≤ (1/W^30)^n)) ?_
  rw [← mul_pow]
  have big : 2 < W^4 := lt_of_lt_of_le (by linarith only [large]) (le_self_pow₀ wp (by decide))
  apply pow_lt_pow_left₀ _ (by positivity) (Nat.cast_pos.mp np).ne'
  field_simp
  exact big

end Slender

theorem slender_rank {Y : Type} [Fintype Y] [Nonempty Y] (D : Matrix Y Y ℂ)
    {W f : ℝ} (wp : 10^30 ≤ W) (big : W^100 ≤ f) (rank : (D.rank:ℝ) ≤ 2*f)
    (diag : ∀ y, 1/2 ≤ ‖D y y‖)
    (other : ∀ y z, y ≠ z → ‖D y z‖ ≤ 1/W^30) :
    log (Fintype.card Y:ℝ) ≤ f/W^20 := by
  have large : 100 ≤ W := le_trans (by norm_num) wp
  have w1 : 1 ≤ W := by linarith only [large]
  have pos := zero_lt_one.trans_le w1
  have fp := (pow_pos pos _).trans_le big
  let n := ⌈f/W^25⌉₊
  have one : 1 ≤ f/W^25 :=
    (one_le_div (by positivity)).mpr ((pow_le_pow_right₀ w1 (by decide)).trans big)
  have lo : f/W^25 ≤ n := Nat.le_ceil _
  have hi : (n:ℝ) ≤ 2*(f/W^25) := by
    have u : (n:ℝ) < f/W^25 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [one,u]
  have b := log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
    (Slender.bound D large fp lo rank diag other)
  rw [log_pow,log_pow,Nat.cast_ofNat] at b
  apply b.trans
  calc
    _ ≤ 2*(f/W^25)*(26*W) := by
      have := log_nonneg w1
      gcongr
      exact log_le_self pos.le
    _ ≤ _ := by
      have high : 52 ≤ W^4 :=
        le_trans (by linarith only [large]) (le_self_pow₀ w1 (by decide))
      field_simp
      linarith only [high]

end BabaiDiameter.LogLog.Packing
