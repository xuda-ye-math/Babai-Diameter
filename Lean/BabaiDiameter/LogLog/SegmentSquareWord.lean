import BabaiDiameter.LogLog.SegmentSquareCloud

/-! Intertwining errors add along a word. Taking an inverse costs the
same error, since both letters act unitarily. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Squares

variable {I J G : Type}

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Group G]
   {A B : Matrix I I ℂ} {U : G →* Matrix J J ℂ} {W : Matrix J I ℂ}
   {x y : G} {u v : ℝ}

structure Word (U : G →* Matrix J J ℂ) (W : Matrix J I ℂ)
    (x : G) (A : Matrix I I ℂ) (u : ℝ) : Prop where
  unit : A ∈ unitaryGroup I ℂ
  err : (U x*W-W*A).frobeniusNorm ≤ u

namespace Word

theorem mono (h : Word U W x A u) (le : u ≤ v) : Word U W x A v :=
  ⟨h.unit,h.err.trans le⟩

theorem mul (h : Word U W x A u) (k : Word U W y B v)
    (uni : ∀ g, U g ∈ unitaryGroup J ℂ) : Word U W (x*y) (A*B) (u+v) := by
  have gx : (U x)ᴴ*U x = 1 := mem_unitaryGroup_iff'.mp (uni x)
  have b : B*Bᴴ = 1 := mem_unitaryGroup_iff.mp k.unit
  refine ⟨unit_mul h.unit k.unit,?_⟩
  rw [show U (x*y)*W-W*(A*B) = (U x*W-W*A)*B + U x*(U y*W-W*B) by
    rw [map_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.mul_assoc]
    abel]
  apply (frobeniusNorm_add_le _ _).trans
  rw [frobeniusNorm_mul_coisometry _ b,frobeniusNorm_isometry_mul gx]
  exact add_le_add h.err k.err

theorem inv (h : Word U W x A u) (uni : ∀ g, U g ∈ unitaryGroup J ℂ) :
    Word U W x⁻¹ Aᴴ u := by
  have gx : (U x⁻¹)ᴴ*U x⁻¹ = 1 := mem_unitaryGroup_iff'.mp (uni x⁻¹)
  have a : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp h.unit
  have aa : A*Aᴴ = 1 := mem_unitaryGroup_iff.mp h.unit
  have ax : Aᴴ*(Aᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose,a]
  refine ⟨unit_adj h.unit,?_⟩
  rw [frobeniusNorm_sub_comm,show W*Aᴴ-U x⁻¹*W = U x⁻¹*(U x*W-W*A)*Aᴴ by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul,
      Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,aa,Matrix.mul_one],
    frobeniusNorm_mul_coisometry _ ax,frobeniusNorm_isometry_mul gx]
  exact h.err

theorem comm (h : Word U W x A u) (k : Word U W y B v)
    (uni : ∀ g, U g ∈ unitaryGroup J ℂ) :
    Word U W ⁅x,y⁆ (bracket A B) (2*u+2*v) := by
  rw [commutatorElement_def]
  exact (((h.mul k uni).mul (h.inv uni) uni).mul (k.inv uni) uni).mono (le_of_eq (by ring))

theorem join {g : G} {C : Matrix I I ℂ} (h : Word U W x A u) (k : Word U W y B u)
    (l : Word U W g C u) (uni : ∀ g, U g ∈ unitaryGroup J ℂ) :
    Word U W ⁅g*x*g⁻¹,y⁆ (bracket (turn C A) B) (8*u) :=
  (((l.mul h uni).mul (l.inv uni) uni).comm k uni).mono (le_of_eq (by ring))

theorem finish (h : Word U W x A u) (iso : Wᴴ*W = 1) (ξ : ℂ) :
    (U x*W-ξ • W).frobeniusNorm ≤ u + (delta A ξ).frobeniusNorm := by
  rw [show U x*W-ξ • W = U x*W-W*A + W*delta A ξ by
    rw [delta,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]; abel]
  apply (frobeniusNorm_add_le _ _).trans
  rw [frobeniusNorm_isometry_mul iso]
  exact add_le_add h.err le_rfl

end Word
end Squares
end BabaiDiameter.LogLog.Bridge
