import BabaiDiameter.LogLog.CycleLog

/-! The cycle acts on a pair of registers. Its two edge involutions
sum to the cycle plus its adjoint. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

def cost {J : Type} [Fintype J] [DecidableEq J] (D T : Matrix J J ℂ) : ℝ :=
  (T*D).trace.re - Fintype.card J - Real.log D.det.re - Real.log T.det.re

namespace Cycle

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def double (W : Matrix I J ℂ) : Matrix (I ⊕ I) (J ⊕ J) ℂ :=
  fromBlocks W 0 0 W

def turn (U : G →* Matrix I I ℂ) (x h : G) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  fromBlocks 0 (U (x*h⁻¹)) (U h) 0

def edge (U : G →* Matrix I I ℂ) (z : G) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  fromBlocks 0 (U z)ᴴ (U z) 0

def precision (A : Matrix I I ℂ) (P : Matrix I J ℂ) (α : ℝ) :=
  (1/(1-α^2)) • (1-α • (Pᴴ*A*P))

omit [DecidableEq I] [Fintype J] in
theorem double_isometry {W : Matrix I J ℂ} (iso : Wᴴ*W = 1) :
    (double W)ᴴ*double W = 1 := by
  simp [double,fromBlocks_conjTranspose,fromBlocks_multiply,iso,fromBlocks_one]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem double_block (W : Matrix I J ℂ) (A B C D : Matrix I I ℂ) :
    (double W)ᴴ*fromBlocks A B C D*double W =
      fromBlocks (Wᴴ*A*W) (Wᴴ*B*W) (Wᴴ*C*W) (Wᴴ*D*W) := by
  simp [double,fromBlocks_conjTranspose,fromBlocks_multiply]

omit [DecidableEq I] in
theorem block_trace (A B C D : Matrix I I ℂ) :
    trace (fromBlocks A B C D) = A.trace+D.trace := by
  simp [Matrix.trace,Fintype.sum_sum_type]

omit [DecidableEq I] [DecidableEq J] in
theorem double_trace (W : Matrix I J ℂ) (A B C D : Matrix I I ℂ) :
    trace ((double W)ᴴ*fromBlocks A B C D*double W) = (Wᴴ*A*W).trace+(Wᴴ*D*W).trace := by
  rw [double_block,block_trace]

variable (U : G →* Matrix I I ℂ) (uni : ∀ g, U g ∈ unitaryGroup I ℂ)

theorem edge_star (z : G) : (edge U z)ᴴ = edge U z := by
  simp [edge,fromBlocks_conjTranspose]

omit [DecidableEq J] in
theorem edge_trace (z : G) (W : Matrix I J ℂ) :
    trace ((double W)ᴴ*edge U z*double W) = 0 := by
  rw [edge,double_trace]
  simp

include uni

theorem edge_unitary (z : G) : edge U z ∈ unitaryGroup (I ⊕ I) ℂ := by
  have h : (U z)ᴴ*U z = 1 := mem_unitaryGroup_iff'.mp (uni z)
  have k : U z*(U z)ᴴ = 1 := mem_unitaryGroup_iff.mp (uni z)
  apply mem_unitaryGroup_iff'.mpr
  rw [star_eq_conjTranspose,edge_star]
  simp [edge,fromBlocks_multiply,h,k,fromBlocks_one]

theorem turn_unitary (x h : G) : turn U x h ∈ unitaryGroup (I ⊕ I) ℂ := by
  have k (z : G) : (U z)ᴴ*U z = 1 := mem_unitaryGroup_iff'.mp (uni z)
  apply mem_unitaryGroup_iff'.mpr
  rw [star_eq_conjTranspose]
  simp only [turn,fromBlocks_conjTranspose,fromBlocks_multiply,k,fromBlocks_one,
    conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]

theorem edges (x h : G) : edge U h + edge U (h*x⁻¹) = turn U x h + (turn U x h)ᴴ := by
  have a : (U (h*x⁻¹))ᴴ = U (x*h⁻¹) := by rw [Plateau.unit_inv uni,_root_.mul_inv_rev,inv_inv]
  have b := congrArg Matrix.conjTranspose a
  rw [conjTranspose_conjTranspose] at b
  rw [edge,edge,turn,fromBlocks_conjTranspose,fromBlocks_add,fromBlocks_add,
    a,← b,conjTranspose_zero,add_comm (U h)ᴴ]

end Cycle
end BabaiDiameter.LogLog.Quantum
