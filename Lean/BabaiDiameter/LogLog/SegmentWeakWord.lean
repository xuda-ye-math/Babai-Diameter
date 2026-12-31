import BabaiDiameter.LogLog.SegmentWeakChoose

/-! Multiplication and inversion in a word preserve the linear error
budget, even when no values of the compressed model are prescribed on
the resulting group element. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder commutatorElement Classical

namespace Weak

variable {G I J X : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

structure Word (V : BallSystem G) (U : G →* Matrix J J ℂ) (W : Matrix J I ℂ)
    (a ε : ℝ) (x : G) (A : Matrix I I ℂ) (l : ℝ) : Prop where
  radius : 0 ≤ l*a
  mem : x ∈ V.sets (l*a)
  unit : A ∈ unitaryGroup I ℂ
  near : (U x*W-W*A).frobeniusNorm ≤ l*ε

namespace Word
variable {V : BallSystem G} {U : G →* Matrix J J ℂ} {W : Matrix J I ℂ}
    {a ε l r : ℝ} {x y : G} {A B : Matrix I I ℂ}

theorem letter (ap : 0 ≤ a) (hx : x ∈ V.sets a) (u : A ∈ unitaryGroup I ℂ)
    (near : (U x*W-W*A).frobeniusNorm ≤ ε) : Word V U W a ε x A 1 :=
  ⟨by rwa [one_mul],by rwa [one_mul],u,by rwa [one_mul]⟩

theorem mul (f : Word V U W a ε x A l) (g : Word V U W a ε y B r)
    (uni : ∀ z, U z ∈ unitaryGroup J ℂ) : Word V U W a ε (x*y) (A*B) (l+r) := by
  refine ⟨by rw [add_mul]; exact add_nonneg f.radius g.radius,
    by rw [add_mul]; exact V.mul f.radius g.radius f.mem g.mem,
    (unitaryGroup I ℂ).mul_mem f.unit g.unit,?_⟩
  have u : (U x)ᴴ*U x = 1 := mem_unitaryGroup_iff'.mp (uni x)
  have v : B*Bᴴ = 1 := mem_unitaryGroup_iff.mp g.unit
  have eq : U (x*y)*W-W*(A*B) = U x*(U y*W-W*B)+(U x*W-W*A)*B := by
    rw [map_mul,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,sub_add_sub_cancel]
  rw [eq,add_mul,add_comm (l*ε)]
  apply (frobeniusNorm_add_le _ _).trans
  rw [frobeniusNorm_isometry_mul u,frobeniusNorm_mul_coisometry _ v]
  exact add_le_add g.near f.near

theorem inv (f : Word V U W a ε x A l) (uni : ∀ z, U z ∈ unitaryGroup J ℂ) :
    Word V U W a ε x⁻¹ Aᴴ l := by
  refine ⟨f.radius,V.inv f.mem,Unitary.star_mem f.unit,?_⟩
  have u : (U x)ᴴ*U x = 1 := mem_unitaryGroup_iff'.mp (uni x)
  have v : A*Aᴴ = 1 := mem_unitaryGroup_iff.mp f.unit
  have t : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp f.unit
  rw [← frobeniusNorm_isometry_mul u,← frobeniusNorm_mul_coisometry _ v,Matrix.mul_sub,
    ← Matrix.mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.one_mul,Matrix.sub_mul,
    Matrix.mul_assoc (U x),Matrix.mul_assoc W,t,Matrix.mul_one,frobeniusNorm_sub_comm]
  exact f.near

theorem extend (f : Word V U W a ε x A l) (le : l ≤ r) (ap : 0 ≤ a) (ep : 0 ≤ ε) :
    Word V U W a ε x A r := by
  have m := mul_le_mul_of_nonneg_right le ap
  exact ⟨f.radius.trans m,V.mono m f.mem,f.unit,f.near.trans (mul_le_mul_of_nonneg_right le ep)⟩

theorem action (f : Word V U W a ε x A l) (g : Word V U W a ε y B r)
    (uni : ∀ z, U z ∈ unitaryGroup J ℂ) :
    Word V U W a ε (x*y*x⁻¹) (A*B*Aᴴ) (l+r+l) :=
  (f.mul g uni).mul (f.inv uni) uni

theorem comm (f : Word V U W a ε x A l) (g : Word V U W a ε y B r)
    (uni : ∀ z, U z ∈ unitaryGroup J ℂ) :
    Word V U W a ε ⁅x,y⁆ (bracket A B) (l+r+l+r) := by
  rw [commutatorElement_def]
  exact (f.action g uni).mul (g.inv uni) uni

theorem finish (f : Word V U W a ε x A l) (iso : Wᴴ*W = 1) :
    (U x*W-W).frobeniusNorm ≤ l*ε + (A-1).frobeniusNorm := by
  apply (frobeniusNorm_sub_le_add_sub _ (W*A) _).trans
  refine add_le_add f.near (le_of_eq ?_)
  rw [← frobeniusNorm_isometry_mul iso,Matrix.mul_sub,Matrix.mul_one]

end Word

end Weak
end BabaiDiameter.LogLog.Bridge
