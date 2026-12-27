import BabaiDiameter.Motion.Model
import BabaiDiameter.Balance.Iteration

/-! Propagation of a phase estimate to a nonidentity commutator. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix Balance
open scoped commutatorElement
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {ε t a : ℝ}
  (V : BallSystem G) (h : LocalModel Ω ε M) {B : Matrix I I ℂ}
  (inv : Balanced (M '' (V.sets t : Set G)) B a)
  (err : ε * B.frobeniusNorm ≤ a)
  {w y l : G} {c : ℂ}
include h inv err

theorem conjugate_speed (tp : 0 ≤ t) (dom : V.sets (3*t) ⊆ Ω)
    (hl : l ∈ V.sets t) (hy : y ∈ V.sets t) (hc : ‖c‖ = 1) :
    speed B (M (l*y*l⁻¹)) c ≤ speed B (M y) c + 4*a := by
  have sub := (V.mono (by linarith : t ≤ 3*t)).trans dom
  apply (speed_op B _ (rot (M l) (M y)) _).trans
  have first := mul_le_mul_of_nonneg_right (conjugation V h tp dom hl hy)
    (frobeniusNorm_nonneg B)
  have second := rotate_speed B (h.unitary _ (sub hl)) (h.unitary _ (sub hy)) hc
  linarith only [first,second,err,inv _ ⟨l,hl,rfl⟩]

theorem comm_speed (tp : 0 ≤ t) (dom : V.sets (4*(3*t)) ⊆ Ω)
    (hw : w ∈ V.sets t) (hy : y ∈ V.sets (3*t)) (hc : ‖c‖ = 1) :
    speed B (M ⁅w,y⁆) 1 ≤ 2*speed B (M y) c + 5*a := by
  have sub := (V.mono (by linarith : 3*t ≤ 4*(3*t))).trans dom
  have w3 := V.mono (by linarith : t ≤ 3*t) hw
  apply (speed_op B _ (bracket (M w) (M y)) _).trans
  have first := mul_le_mul_of_nonneg_right (commutator V h (by positivity) dom w3 hy)
    (frobeniusNorm_nonneg B)
  have second := bracket_speed B (h.unitary _ (sub w3)) (h.unitary _ (sub hy)) hc
  linarith only [first,second,err,inv _ ⟨w,hw,rfl⟩]

theorem propagate (tp : 0 ≤ t) (dom : V.sets (12*t) ⊆ Ω) (ap : 0 ≤ a)
    (hw : w ∈ V.sets t) (hl : l ∈ V.sets t) (hy : y ∈ V.sets t)
    (hc : ‖c‖ = 1) (le : speed B (M y) c ≤ 100*a) :
    speed B (M ⁅w,l*y*l⁻¹⁆) 1 ≤ 220*a := by
  have step := conjugate_speed V h inv err tp
    ((V.mono (by linarith : 3*t ≤ 12*t)).trans dom) hl hy hc
  have mem := V.mono (by linarith : 2*t+t ≤ 3*t) (V.conjugate tp tp hl hy)
  apply (comm_speed V h inv err tp (by rwa [show 4*(3*t)=12*t by ring]) hw mem hc).trans
  linarith only [step,le,ap]

end BabaiDiameter.Motion
