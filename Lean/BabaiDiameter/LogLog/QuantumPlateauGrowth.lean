import BabaiDiameter.LogLog.QuantumPlateauRoots
import BabaiDiameter.LogLog.QuantumPlateauSpan

/-! Compare the two midpoints in the sum of the original and translated
subspaces. The density bound cancels the dimension in the modulus. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Plateau

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B U : Matrix ι ι ℂ}

variable {d L ε : ℝ} {P E : Matrix ι ι ℂ}

theorem scale (lp : 1 ≤ L) (ep : 0 < ε) (es : ε ≤ 1/32) : 1 ≤ log (2*L/ε) := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2^2)
    (show 2^2 ≤ 2*L/ε from (le_div_iff₀ ep).mpr (by linarith only [lp,es]))
  rw [log_pow,Nat.cast_ofNat] at h
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h2
  linarith only [h,h2]

theorem error {n : ℝ} (dp : 1 ≤ d) (lp : 1 ≤ L) (ep : 0 < ε) (es : ε ≤ 1/32)
    (np : 0 < n) (dim : n ≤ 2*d) :
    4*ε * log (exp 1 * n * (2*L/d) / (4*ε)) ≤ 8*ε*log (2*L/ε) := by
  have p := zero_lt_one.trans_le dp
  have l := zero_lt_one.trans_le lp
  have size : exp 1 * n * (2*L/d) / (4*ε) ≤ exp 1 * (2*L/ε) := by
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dim (exp_nonneg 1))
        (by positivity : 0 ≤ 2*L/d)) (by positivity))
    field_simp
    linarith only [l]
  have h := log_le_log (by positivity) size
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp] at h
  linarith only [mul_le_mul_of_nonneg_left h ep.le,
    mul_le_mul_of_nonneg_left (scale lp ep es) ep.le]

theorem loss (ha : State A) (hb : State B) (proj : IsStarProjection P)
    (sa : P*A=A) (sb : P*B=B) (dim : (P.rank:ℝ) ≤ 2*d) (dp : 1 ≤ d) (lp : 1 ≤ L)
    (cap : d*B.opNorm ≤ 2*L) (ep : 0 < ε) (es : ε ≤ 1/32)
    (dist : (A-B).traceNorm ≤ 4*ε) :
    entropy A - entropy B ≤ 8*ε*log (2*L/ε) := by
  obtain ⟨V,isom,image⟩ := proj.exists_isometry
  obtain ⟨a,ea⟩ := compressed (W:=V) ha (by rw [image,sa])
  obtain ⟨b,eb⟩ := compressed (W:=V) hb (by rw [image,sb])
  have p := zero_lt_one.trans_le dp
  have l := zero_lt_one.trans_le lp
  have bound : (Vᴴ*B*V).opNorm ≤ 2*L/d := by
    rw [← opNorm_isometry_conj isom,eb,le_div_iff₀' p]
    exact cap
  have close : (Vᴴ*A*V - Vᴴ*B*V).traceNorm ≤ 4*ε := by
    rw [← traceNorm_isometry_conj isom,Matrix.mul_sub,Matrix.sub_mul,ea,eb]
    exact dist
  have h := entropy_sub_le b a (Matrix.le_iff.mp
    ((b.1.opNorm_le_iff_le_smul_one (by positivity)).mp bound)) close (by linarith only [es])
  rw [← iso_entropy isom a.1,← iso_entropy isom b.1,ea,eb] at h
  apply h.trans
  exact error dp lp ep es a.card_pos (by rwa [Fintype.card_fin])

omit [Fintype ι] [DecidableEq ι] in
def half (A B : Matrix ι ι ℂ) := (1/2:ℝ) • (A+B)

omit [DecidableEq ι] in
theorem half_cap (dp : 1 ≤ d) (a : d*A.opNorm ≤ 2*L) (b : d*B.opNorm ≤ 2*L) :
    d*(half A B).opNorm ≤ 2*L := by
  rw [half,opNorm_real_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [a,b,mul_le_mul_of_nonneg_left (opNorm_add_le A B) (zero_le_one.trans dp)]

omit [DecidableEq ι] in
theorem half_supp (a : P*A = A) (b : P*B = B) : P*half A B = half A B := by
  rw [half,Matrix.mul_smul,Matrix.mul_add,a,b]

theorem half_dist {X Y : Matrix ι ι ℂ} {u : ℝ}
    (a : (A-X).traceNorm ≤ u) (b : (B-Y).traceNorm ≤ u) :
    (half A B - half X Y).traceNorm ≤ u := by
  rw [half,half,← smul_sub,add_sub_add_comm,traceNorm_real_smul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [a,b,traceNorm_add_le (A-X) (B-Y)]

theorem gain (ha : State A) (hb : State B) (hu : U ∈ unitaryGroup ι ℂ)
    (sa : E*A=A) (sb : E*B=B) (dim : (E.rank:ℝ) ≤ d) (dp : 1 ≤ d) (lp : 1 ≤ L)
    (ca : d*A.opNorm ≤ 2*L) (cb : d*B.opNorm ≤ 2*L) (ep : 0 < ε) (es : ε ≤ 1/32)
    (dist : (B-U*A*Uᴴ).traceNorm ≤ 8*ε) :
    (A.sqrt*U-U*A.sqrt).frobeniusNorm^2 ≤
      4 * (entropy (half A B) - entropy A + 8*ε*log (2*L/ε)) := by
  obtain ⟨P,hp,r,p,q⟩ := joint E U
  have rank : (P.rank:ℝ) ≤ 2*d := by
    rw [two_mul]
    apply (Nat.cast_le.mpr r).trans
    rw [Nat.cast_add]
    exact add_le_add dim dim
  have sub : P*A=A := by rw [← sa,← Matrix.mul_assoc,p]
  have sub' : P*B=B := by rw [← sb,← Matrix.mul_assoc,p]
  have image : P*(U*A*Uᴴ) = U*A*Uᴴ := by
    rw [← sa,← Matrix.mul_assoc U E,← Matrix.mul_assoc P,← Matrix.mul_assoc P,q]
  have near : (half A (U*A*Uᴴ) - half A B).traceNorm ≤ 4*ε := by
    rw [half,half,← smul_sub,add_sub_add_left_eq_sub,traceNorm_real_smul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),traceNorm_sub_comm]
    linarith only [dist]
  have h := loss (fair ha (ha.conj hu)).1 (fair ha hb).1 hp
    (half_supp sub image) (half_supp sub sub') rank dp lp (half_cap dp ca cb) ep es near
  apply (commutator ha hu).trans
  unfold half
  linarith only [h]

end Plateau
end BabaiDiameter.LogLog.Quantum
