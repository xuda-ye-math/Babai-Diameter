import BabaiDiameter.Motion.Propagation
import BabaiDiameter.Balance.Gram

/-! The second conjugate can be chosen after the complete list is known. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix Balance
open scoped commutatorElement
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {ε t a s : ℝ}
  (V : BallSystem G) (h : LocalModel Ω ε M) {B : Matrix I I ℂ}
  {w y l z : G}
include h

theorem comm_data (tp : 0 ≤ t) (dom : V.sets (12*t) ⊆ Ω)
    (inv : Balanced (M '' (V.sets t : Set G)) B a)
    (err : ε * B.frobeniusNorm ≤ a) (ap : 0 ≤ a)
    (ef : 3*ε*Real.sqrt (Fintype.card I) ≤ (M w-1).frobeniusNorm)
    (hw : w ∈ V.sets t) (hl : l ∈ V.sets t) (hy : y ∈ V.sets t)
    {c : ℂ} (hc : ‖c‖ = 1) (le : speed B (M y) c ≤ 100*a)
    (eq : z = ⁅w,l*y*l⁻¹⁆) :
    z ∈ V.sets (8*t) ∧ (M z-1).frobeniusNorm ≤ 3*(M w-1).frobeniusNorm ∧
    speed B (M z) 1 ≤ 220*a := by
  subst z
  have mem := V.mono (by linarith : 2*t+t ≤ 3*t) (V.conjugate tp tp hl hy)
  refine ⟨V.mono (by linarith : 2*t+2*(3*t) ≤ 8*t)
    (V.commutator tp (by positivity) hw mem),?_,
    propagate V h inv err tp dom ap hw hl hy hc le⟩
  apply (comm_le V h (by positivity) (by rwa [show 4*(3*t)=12*t by ring])
    (V.mono (by linarith : t ≤ 3*t) hw) mem).trans
  linarith only [ef]

theorem rotate_data (tp : 0 ≤ t) (dom : V.sets (8*t) ⊆ Ω)
    (inv : Balanced (M '' (V.sets t : Set G)) B a)
    (hl : l ∈ V.sets t) (hz : z ∈ V.sets (8*t))
    (size : (M z-1).frobeniusNorm ≤ 3*s) (le : speed B (M z) 1 ≤ 220*a) :
    let D := rot (M l) (M z-1)
    Normal D ∧ D.frobeniusNorm ≤ 3*s ∧ (D*B).frobeniusNorm ≤ 222*a := by
  have u := h.unitary _ (dom (V.mono (by linarith : t ≤ 8*t) hl))
  have v := h.unitary _ (dom hz)
  refine ⟨rotate_normal u (deviation v),(rotated u _).trans_le size,?_⟩
  rw [rot_dev u,← at_one]
  linarith only [rotate_speed B u v (norm_one : ‖(1:ℂ)‖ = 1),le,inv _ ⟨l,hl,rfl⟩]

end BabaiDiameter.Motion
