import BabaiDiameter.Motion.Budget
import BabaiDiameter.Motion.Rotation
import BabaiDiameter.Balance.Sample

/-! Find one nonidentity commutator whose matrix deviation is small. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix Balance
open scoped commutatorElement
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {ε t : ℝ} {n : ℕ} {V : BallSystem G}
  {g : Fin n → G} {U L : Fin n → Matrix I I ℂ} {w z : G}
  (b : Budget V n t Ω ε M) (a : Sample V M ε t w g U L)
include b a

theorem choose (hw : w ∈ V.sets t) (nw : w ≠ 1)
    (hz : z ∈ V.sets (8*t)) (nz : z ≠ 1)
    (size : (M z-1).frobeniusNorm ≤ 3*(M w-1).frobeniusNorm)
    (slow : speed (gram L) (M z) 1 ≤ 220*(n*(M w-1).frobeniusNorm/10^50)) :
    ∃ i, ∃ l ∈ V.sets t, ⁅g i*w*(g i)⁻¹,l*z*l⁻¹⁆ ≠ 1 ∧
      let E := rot (M l) (M z-1)
      (L i*E-E*L i).frobeniusNorm ≤ (M w-1).frobeniusNorm/4 := by
  have nx (i : Fin n) : g i*w*(g i)⁻¹ ≠ 1 := by
    intro he
    apply nw
    apply (MulAut.conj (g i)).injective
    rw [map_one]
    exact he
  obtain ⟨l,hl,F,many,good⟩ := b.sim _ nx _ nz
  have sub := (V.mono (by linarith only [b.pos] : 8*t ≤ 12*t)).trans b.twelve
  obtain ⟨no,sz,bd⟩ := rotate_data V b.model b.pos sub a.invariant hl hz size slow
  have sp : 0 < (M w-1).frobeniusNorm := lt_of_lt_of_le (by norm_num) (b.floor hw nw)
  have np := b.np
  obtain ⟨i,hi,le⟩ := witness sp np L a.normal no sz
    (bd.trans (by linarith only [show 0 ≤ (n:ℝ)*(M w-1).frobeniusNorm by positivity])) F many
  exact ⟨i,l,hl,good i hi,le⟩

end BabaiDiameter.Motion
