import BabaiDiameter.LogLog.QuantumTest
import BabaiDiameter.LogLog.QuantumOrderedLabels

/-! The relative entropy of two states controls the squared distance
of their positive square roots. Both eigenbases act on the same space. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Plateau

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B U : Matrix ι ι ℂ}

theorem scalar {a b : ℝ} {z : ℂ} (p : 0 ≤ a) (q : 0 ≤ b) (zero : b = 0 → a = 0 ∨ z = 0) :
    2 * (a * Complex.normSq z - (√a * √b) * Complex.normSq z) ≤
      a * (log a - log b) * Complex.normSq z := by
  rcases p.eq_or_lt with h|hp
  · rw [← h]; simp
  rcases q.eq_or_lt with h|hq
  · rw [(zero h.symm).resolve_left hp.ne']; simp
  have h := log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hq) (Real.sqrt_pos.mpr hp))
  rw [log_div (Real.sqrt_pos.mpr hq).ne' (Real.sqrt_pos.mpr hp).ne',
    Real.log_sqrt q,Real.log_sqrt p] at h
  have k := mul_le_mul_of_nonneg_left h p
  have eq : a * (√b / √a) = √a * √b := by
    rw [← mul_div_assoc,div_eq_iff (Real.sqrt_pos.mpr hp).ne',mul_right_comm (√a),
      Real.mul_self_sqrt p]
  rw [mul_sub a _ 1,eq] at k
  rw [← sub_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [k]) (Complex.normSq_nonneg _)

theorem cross {V : Matrix ι ι ℂ} {a b : ι → ℝ}
    (da : A.IsDiagonalization U a) (db : B.IsDiagonalization V b) :
    (A*B).trace.re = ∑ i, ∑ j, a i*b j * Complex.normSq ((Vᴴ*U) j i) := by
  rw [trace_one da db,db.conjTranspose_mul_eq,Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul]
  change a i * (star ((Vᴴ*U) j i) * ((b j:ℂ) * (Vᴴ*U) j i)).re = _
  rw [mul_left_comm,Complex.star_def,mul_comm ((starRingEnd ℂ) _),
    Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,mul_assoc]

theorem norm_sq (ha : State A) : A.sqrt.frobeniusNorm^2 = 1 := by
  rw [frobeniusNorm_sq_eq_re_trace,conjTranspose_sqrt,ha.1.sqrt_mul_self,
    RCLike.re_to_complex,ha.re]

theorem root_rel (ha : State A) (hb : State B) (hs : supported A B) :
    (A.sqrt-B.sqrt).frobeniusNorm^2 ≤ rel A B := by
  have da := ha.1.isHermitian.isDiagonalization
  have db := hb.1.isHermitian.isDiagonalization
  have h : 2 * (A.trace.re - (A.sqrt*B.sqrt).trace.re) ≤ rel A B := by
    rw [trace_weights da db,cross ha.1.isDiagonalization_sqrt hb.1.isDiagonalization_sqrt,
      trace_rel da db]
    simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      scalar (da.posSemidef_iff.mp ha.1 i) (db.posSemidef_iff.mp hb.1 j)
        (supported_entry da db hs i j)
  rw [frobeniusNorm_sub_sq,norm_sq ha,norm_sq hb,conjTranspose_sqrt,RCLike.re_to_complex]
  rw [ha.re] at h
  linarith only [h]

theorem midpoint (ha : State A) (hb : State B) :
    (A.sqrt-B.sqrt).frobeniusNorm^2 ≤
      4 * (entropy ((1/2:ℝ) • (A+B)) - (entropy A + entropy B)/2) := by
  let M := (1/2:ℝ) • (A+B)
  obtain ⟨m,h,k⟩ := fair ha hb
  have triangle := frobeniusNorm_sub_le_add_sub A.sqrt M.sqrt B.sqrt
  rw [frobeniusNorm_sub_comm M.sqrt B.sqrt] at triangle
  apply (pow_le_pow_left₀ (frobeniusNorm_nonneg _) triangle 2).trans
  rw [fair_info]
  change _ ≤ 4 * ((rel A M + rel B M)/2)
  linarith only [root_rel ha m h,root_rel hb m k,
    sq_nonneg ((A.sqrt-M.sqrt).frobeniusNorm - (B.sqrt-M.sqrt).frobeniusNorm)]

theorem conjugate (ha : State A) (hu : U ∈ unitaryGroup ι ℂ) :
    (U*A*Uᴴ).sqrt = U*A.sqrt*Uᴴ := by
  apply ((posSemidef_sqrt A).mul_mul_conjTranspose_same U).sqrt_eq_of_mul_self_eq
  have eq : Uᴴ*U = 1 := mem_unitaryGroup_iff'.mp hu
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,eq,Matrix.one_mul,← Matrix.mul_assoc A.sqrt A.sqrt,ha.1.sqrt_mul_self]

theorem commutator (ha : State A) (hu : U ∈ unitaryGroup ι ℂ) :
    (A.sqrt*U-U*A.sqrt).frobeniusNorm^2 ≤
      4 * (entropy ((1/2:ℝ) • (A+U*A*Uᴴ)) - entropy A) := by
  have h := midpoint ha (ha.conj hu)
  have eq : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  rw [entropy_conj ha hu,conjugate ha hu] at h
  rw [← frobeniusNorm_mul_coisometry (A.sqrt*U-U*A.sqrt)
    (V:=Uᴴ) (by rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff'.mp hu),
    Matrix.sub_mul,Matrix.mul_assoc A.sqrt U,eq,Matrix.mul_one]
  linarith only [h]

end Plateau
end BabaiDiameter.LogLog.Quantum
