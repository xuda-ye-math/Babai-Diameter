import BabaiDiameter.Motion.Perturb

/-! Return a small additive matrix commutator to an actual short group word. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix Balance
open scoped commutatorElement
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {ε b s : ℝ}
  (V : BallSystem G) (h : LocalModel Ω ε M)
  {w z g l : G} {U : Matrix I I ℂ}
include h

theorem return_bound (bp : 0 ≤ b) (dom : V.sets (4*(3*b)) ⊆ Ω)
    (hw : w ∈ V.sets b) (hz : z ∈ V.sets b)
    (hg : g ∈ V.sets b) (hl : l ∈ V.sets b)
    (un : U ∈ unitaryGroup I ℂ)
    {r : ℝ} (er : (M g - U).opNorm ≤ r)
    (small : (11*ε+4*r)*Real.sqrt (Fintype.card I) ≤ s/4)
    (br : let D := rot U (M w-1)
          let E := rot (M l) (M z-1)
          (D*E-E*D).frobeniusNorm ≤ s/4) :
    let v := ⁅g*w*g⁻¹,l*z*l⁻¹⁆
    v ∈ V.sets (4*(3*b)) ∧ (M v-1).frobeniusNorm ≤ s/2 := by
  have sub := (V.mono (by linarith : 3*b ≤ 4*(3*b))).trans dom
  have sub' := (V.mono (by linarith : b ≤ 3*b)).trans sub
  have y := V.mono (by linarith : 2*b+b ≤ 3*b) (V.conjugate bp bp hl hz)
  have x := V.mono (by linarith : 2*b+b ≤ 3*b) (V.conjugate bp bp hg hw)
  have ul := h.unitary _ (sub' hl)
  have uw := h.unitary _ (sub' hw)
  have uz := h.unitary _ (sub' hz)
  refine ⟨V.mono (by linarith : 2*(3*b)+2*(3*b) ≤ 4*(3*b))
      (V.commutator (by positivity) (by positivity) x y),?_⟩
  have lip := approx_bracket V h (by positivity) dom x y (rot_unit un uw) (rot_unit ul uz)
    (approx_conjugation V h bp sub hg hw un er) (conjugation V h bp sub hl hz)
  rw [← rot_dev un,← rot_dev ul] at lip
  dsimp only at br
  linarith only [lip,small,br]

end BabaiDiameter.Motion
