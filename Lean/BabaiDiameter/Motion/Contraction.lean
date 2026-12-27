import BabaiDiameter.Motion.Choose
import BabaiDiameter.Motion.Return

/-! One contraction, valid for either source of the phase obstruction. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix Balance
open scoped commutatorElement
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {ε t : ℝ} {n : ℕ} {V : BallSystem G}
  {g : Fin n → G} {U L : Fin n → Matrix I I ℂ} {w z : G}
  (b : Budget V n t Ω ε M) (a : Sample V M ε t w g U L)
include b a

theorem return_word (hw : w ∈ V.sets t) (nw : w ≠ 1)
    (hz : z ∈ V.sets (8*t)) (nz : z ≠ 1)
    (size : (M z-1).frobeniusNorm ≤ 3*(M w-1).frobeniusNorm)
    (slow : speed (gram L) (M z) 1 ≤ 220*(n*(M w-1).frobeniusNorm/10^50)) :
    ∃ v ∈ V.sets (100*n^2*t), v ≠ 1 ∧
      (M v-1).frobeniusNorm ≤ (M w-1).frobeniusNorm/2 := by
  obtain ⟨i,l,hl,ne,le⟩ := choose b a hw nw hz nz size slow
  dsimp only at le
  rw [a.eq] at le
  have tp := b.pos
  have sub := V.mono (by nlinarith only [show 0 ≤ (n:ℝ)^2*t by positivity] :
    4*(3*(4*(n:ℝ)^2*t)) ≤ 100*n^2*t)
  have small := V.mono (by linarith only [b.lower,tp] : t ≤ 4*n^2*t)
  have mid := V.mono (by linarith only [b.lower,tp] : 8*t ≤ 4*n^2*t)
  obtain ⟨near,ss⟩ := return_bound V b.model (by positivity) (sub.trans b.domain)
    (small hw) (mid hz) (a.short i) (small hl) (a.unit i) (a.error i)
    (b.margin (b.floor hw nw)) le
  exact ⟨_,sub near,ne,ss⟩

theorem contraction (hw : w ∈ V.sets t) (nw : w ≠ 1)
    {y : G} (hy : y ∈ V.sets t) (ny : y ≠ 1)
    {c : ℂ} (hc : ‖c‖ = 1)
    (le : speed (gram L) (M y) c ≤ 100*(n*(M w-1).frobeniusNorm/10^50)) :
    ∃ v ∈ V.sets (100*n^2*t), v ≠ 1 ∧
      (M v-1).frobeniusNorm ≤ (M w-1).frobeniusNorm/2 := by
  obtain ⟨l,hl,ne⟩ := b.sim.single b.np nw ny
  have sp := (frobeniusNorm_nonneg (M w-1))
  have err : ε*(gram L).frobeniusNorm ≤ n*(M w-1).frobeniusNorm/10^50 := by
    apply (mul_le_mul b.fine (gram_bound L a.norm a.op) (frobeniusNorm_nonneg _)
      (by norm_num)).trans
    linarith only [show 0 ≤ (n:ℝ)*(M w-1).frobeniusNorm by positivity]
  obtain ⟨hz,sz,slow⟩ := comm_data V b.model b.pos b.twelve a.invariant err
    (by positivity) (b.first (b.floor hw nw)) hw hl hy hc le rfl
  exact return_word b a hw nw hz ne sz slow

end BabaiDiameter.Motion
