import BabaiDiameter.LogLog.CycleLogCompression

/-! The two-point spectrum gives the edge precision bound when the
compressed involution has zero trace. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Cycle

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def edgeWeight (α : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1/(1-α^2) else -(1/(1-α^2)*α)

def edgeLog (α : ℝ) (i : ℕ) : ℂ :=
  if i = 0 then ((-log (1-α^2)/2 : ℝ):ℂ)
  else (((log (1-α)-log (1+α))/2 : ℝ):ℂ)

theorem edge_spec {α : ℝ} (p : 0 ≤ α) (s : α < 1) (ζ : ℂ) (h : ζ^2 = 1) :
    ∃ y : ℝ, 1/(1+α) ≤ y ∧ y ≤ 1/(1-α) ∧
      (∑ i ∈ range 2, (edgeWeight α i:ℂ)*ζ^i) = (y:ℂ) ∧
      (∑ i ∈ range 2, edgeLog α i*ζ^i) = (Real.log y:ℂ) := by
  have a : 0 < 1-α := sub_pos.mpr s
  have b : 0 < 1+α := by positivity
  have e : 1-α^2 = (1-α)*(1+α) := by ring
  have t : 1/(1+α) ≤ 1/(1-α) :=
    one_div_le_one_div_of_le a (by linarith only [p])
  have g : log (1-α^2) = log (1-α)+log (1+α) := by rw [e,log_mul a.ne' b.ne']
  rcases sq_eq_one_iff.mp h with rfl|rfl
  · refine ⟨1/(1+α),le_rfl,t,?_,?_⟩
    · simp only [sum_range_succ,sum_range_zero,edgeWeight,ite_true,one_ne_zero,ite_false,
        pow_zero,pow_one,mul_one,zero_add,← Complex.ofReal_add,Complex.ofReal_inj,e]
      field_simp
      ring
    simp only [sum_range_succ,sum_range_zero,edgeLog,ite_true,one_ne_zero,ite_false,
      pow_zero,pow_one,mul_one,zero_add,← Complex.ofReal_add,Complex.ofReal_inj,
      one_div,log_inv,g]
    ring
  refine ⟨1/(1-α),t,le_rfl,?_,?_⟩
  · simp only [sum_range_succ,sum_range_zero,edgeWeight,ite_true,one_ne_zero,ite_false,
      pow_zero,pow_one,mul_one,mul_neg,zero_add,← Complex.ofReal_neg,
      ← Complex.ofReal_add,Complex.ofReal_inj,e]
    field_simp
  simp only [sum_range_succ,sum_range_zero,edgeLog,ite_true,one_ne_zero,ite_false,
    pow_zero,pow_one,mul_one,mul_neg,zero_add,← Complex.ofReal_neg,
    ← Complex.ofReal_add,Complex.ofReal_inj,one_div,log_inv,g]
  ring

end Cycle

theorem edge_precision {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (uni : A ∈ unitaryGroup I ℂ) (sa : Aᴴ = A)
    (P : Matrix I J ℂ) (iso : Pᴴ*P = 1) (tr : trace (Pᴴ*A*P) = 0)
    {α : ℝ} (p : 0 ≤ α) (s : α < 1) :
    let T := (1/(1-α^2)) • (1-α • (Pᴴ*A*P))
    T.PosDef ∧ -(Fintype.card J:ℝ)/2*Real.log (1-α^2) ≤ Real.log T.det.re := by
  have period : A^2 = 1 := by
    have e : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp uni
    rwa [sa,← sq] at e
  have pos : 0 < 1/(1+α) := by positivity
  have h := log_compression A uni (by decide : 0 < 2) period
    (Cycle.edgeWeight α) (Cycle.edgeLog α) pos (Cycle.edge_spec p s) P iso
  have comp : Pᴴ*(∑ i ∈ Finset.range 2, Cycle.edgeWeight α i • A^i)*P =
      (1/(1-α^2)) • (1-α • (Pᴴ*A*P)) := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Cycle.edgeWeight,ite_true,
      one_ne_zero,ite_false,pow_zero,pow_one,zero_add,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,iso]
    rw [neg_smul,smul_sub,smul_smul,← sub_eq_add_neg]
  dsimp only at h
  rw [comp] at h
  refine ⟨(Matrix.PosDef.one.smul pos).of_le h.1,?_⟩
  apply le_trans _ h.2.2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Cycle.edgeLog,ite_true,
    one_ne_zero,ite_false,pow_zero,pow_one,zero_add,Matrix.mul_one,iso,tr,
    Matrix.trace_one,mul_zero,Complex.zero_re,add_zero,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  exact le_of_eq (by ring)

end BabaiDiameter.LogLog.Quantum
