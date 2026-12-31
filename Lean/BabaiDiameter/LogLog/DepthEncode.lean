import BabaiDiameter.LogLog.DepthMeter

/-! Reading a bit with a conjugation observable on a weighted matrix vector.
Right multiplication removes the known prefix before conjugation and
restores it afterwards. The resulting coefficient records the cost. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth
open Real Matrix Quantum
open scoped ComplexOrder MatrixOrder Kronecker

open scoped commutatorElement

namespace Encode

variable {G : Type} [Group G] (a : Meter G)

def signal (w : G) := a.U.rep w * a.B

theorem prepend (u w : G) : signal a (u*w) = a.U.rep u * signal a w := by
  rw [signal,signal,map_mul,Matrix.mul_assoc]

theorem append (w u : G) : signal a (w*u) = signal a w * a.U.rep u := by
  rw [signal,signal,map_mul,Matrix.mul_assoc,Matrix.mul_assoc,a.fixed]

theorem norm (w : G) : (signal a w).frobeniusNorm^2 = 1 := by
  have h : (a.U.rep w)ᴴ * a.U.rep w = 1 := mem_unitaryGroup_iff'.mp (a.U.unitary w)
  rw [signal,frobeniusNorm_isometry_mul h,a.norm]

theorem cost (x z p : G) :
    a.cost ⁅x,z⁆ = (signal a (z*p) - signal a (x*z*x⁻¹*p)).frobeniusNorm^2 := by
  have h : a.U.rep (z*p) * (a.U.rep (z*p))ᴴ = 1 := mem_unitaryGroup_iff.mp (a.U.unitary _)
  rw [frobeniusNorm_sub_comm,show x*z*x⁻¹*p = ⁅x,z⁆*(z*p) by
        rw [commutatorElement_def,mul_assoc (x*z*x⁻¹),inv_mul_cancel_left],
    append a ⁅x,z⁆,show signal a (z*p) = a.B * a.U.rep (z*p) by rw [signal,a.fixed],
    ← Matrix.sub_mul,
    frobeniusNorm_mul_coisometry _ h,Meter.cost,Matrix.sub_mul,Matrix.one_mul,signal]

theorem cost_one (x : G) : a.cost ⁅x,(1:G)⁆ = 0 := by
  simp [commutatorElement_def,Meter.cost]

theorem cost_mul {x y : G} (h : a.cost ⁅x,y⁆ = 0) (z : G) :
    a.cost ⁅x,y*z⁆ = a.cost ⁅x,z⁆ := by
  rw [cost a x y 1,mul_one,mul_one,sq_eq_zero_iff,frobeniusNorm_eq_zero,sub_eq_zero] at h
  have e : (a.U.rep y)ᴴ * a.U.rep y = 1 := mem_unitaryGroup_iff'.mp (a.U.unitary y)
  rw [cost a x (y*z) 1,cost a x z 1,mul_one,mul_one,mul_one,mul_one,
    show x*(y*z)*x⁻¹ = (x*y*x⁻¹)*(x*z*x⁻¹) by group,
    append a (x*y*x⁻¹),← h,← append,prepend a y,prepend a y,← Matrix.mul_sub,
    frobeniusNorm_isometry_mul e]

def code (w : G) := vecMulVec (signal a w).vec (star (signal a w).vec)

theorem state (w : G) : State (code a w) := by
  refine ⟨posSemidef_vecMulVec_self_star _,?_⟩
  rw [code,trace_vecMulVec,dotProduct_comm,star_vec_dotProduct_vec,
    trace_conjTranspose_mul_self_eq_frobeniusNorm_sq,norm]
  exact map_one _

def probe (x p : G) := (a.U.rep (p⁻¹*x⁻¹*p))ᵀ ⊗ₖ (a.U.rep x)

theorem probe_op (x p : G) : (probe a x p).opNorm ≤ 1 :=
  opNorm_le_one_of_unitary (kron_unitary
    (transpose_mem_unitaryGroup_iff.mpr (a.U.unitary _)) (a.U.unitary _))

theorem read (x z p : G) :
    (code a (z*p) * probe a x p).trace.re = 1 - a.cost ⁅x,z⁆/2 := by
  have h : a.U.rep x * signal a (z*p) * a.U.rep (p⁻¹*x⁻¹*p) = signal a (x*z*x⁻¹*p) := by
    rw [← prepend,← append,show x*(z*p)*(p⁻¹*x⁻¹*p) = x*z*x⁻¹*p by group]
  rw [trace_mul_comm,code,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,probe,
    kronecker_mulVec_vec,transpose_transpose,h,star_vec_dotProduct_vec,
    cost a x z p,frobeniusNorm_sub_sq,norm,norm]
  change _ = 1 - (1 - 2 * Complex.re _ + 1)/2
  ring

/-- Average code over reversed products of independent fair bits, starting
from the prefix already on the right. -/
def sample : ∀ {n : ℕ}, (Fin n → G) → G → Matrix (a.I × a.I) (a.I × a.I) ℂ
  | 0, _, p => code a p
  | n+1, y, p => (1/2:ℝ) •
      (sample (n := n) (fun i => y i.succ) p + sample (n := n) (fun i => y i.succ) (y 0*p))

theorem read_sample {n : ℕ} (y : Fin n → G) (x : G) (pass : ∀ i, a.cost ⁅x,y i⁆ = 0)
    (z p : G) :
    (sample a y (z*p) * probe a x p).trace.re = 1 - a.cost ⁅x,z⁆/2 := by
  induction n generalizing z with
  | zero => rw [sample,read]
  | succ n ih =>
    have h := ih (fun i => y i.succ) (fun i => pass i.succ)
    rw [sample,← mul_assoc (y 0),Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,
      Complex.smul_re,smul_eq_mul,Complex.add_re,h,h,cost_mul a (pass 0)]
    ring

theorem budget {n : ℕ} (x y : Fin n → G) {γ : ℝ} (gp : 0 < γ)
    (high : ∀ j, γ ≤ a.cost ⁅x j,y j⁆)
    (low : ∀ i j, i < j → a.cost ⁅x i,y j⁆ = 0) (p : G) :
    State (sample a y p) ∧ (n:ℝ) * γ^2 ≤ 5000 * entropy (sample a y p) := by
  induction n generalizing p with
  | zero =>
    rw [sample,Nat.cast_zero,zero_mul]
    exact ⟨state a p,mul_nonneg (by norm_num) (state a p).entropy_nonneg⟩
  | succ n ih =>
    let t : Fin n → G := fun i => y i.succ
    have child := ih (fun i => x i.succ) t (fun i => high i.succ)
      (fun i j h => low _ _ (Fin.succ_lt_succ_iff.mpr h))
    obtain ⟨s,h⟩ := child p
    obtain ⟨s',h'⟩ := child (y 0*p)
    have effect := read_sample a t (x 0) (fun i => low _ _ (Fin.succ_pos i))
    have left := effect 1 p
    rw [one_mul,cost_one] at left
    have gap : γ/2 ≤ (sample a t p * probe a (x 0) p).trace.re -
        (sample a t (y 0*p) * probe a (x 0) p).trace.re := by
      rw [left,effect]
      linarith only [high 0]
    have split := Chain.split_gain s s' (probe_op a (x 0) p) gp gap
    rw [sample,Nat.cast_succ]
    exact ⟨(fair s s').1,by linarith only [h,h',split]⟩

end Encode

theorem Meter.encode {G : Type} [Group G] (a : Meter G) {n : ℕ} (x y : Fin n → G)
    {γ : ℝ} (gp : 0 < γ) (high : ∀ j, γ ≤ a.cost ⁅x j,y j⁆)
    (low : ∀ i j, i < j → a.cost ⁅x i,y j⁆ = 0) :
    (n:ℝ)*γ^2 ≤ 100000 * log (a.dim:ℝ) := by
  obtain ⟨s,h⟩ := Encode.budget a x y gp high low 1
  have top := s.entropy_le
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at top
  unfold Meter.dim
  linarith only [h,top,s.entropy_nonneg]

end BabaiDiameter.LogLog.Depth
