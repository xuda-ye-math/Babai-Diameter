import BabaiDiameter.Motion.Gap
import BabaiDiameter.Motion.Contraction
import BabaiDiameter.Squeeze.Letter

/-! Both obstructions give the same contraction with the same constants. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace BabaiDiameter.Motion
open Matrix Real Balance
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Ω S : Finset G} {M : G → Matrix I I ℂ} {ε t : ℝ} {n : ℕ} {V : BallSystem G}

def Failure (S : Finset G) (M : G → Matrix I I ℂ) (w : G) : Prop :=
  1 - gapMargin < minCoeff M S ∨ 10^210*(M w-1).frobeniusNorm^4 < log S.card

theorem Failure.mono {w v : G} (f : Failure S M w)
    (le : (M v-1).frobeniusNorm ≤ (M w-1).frobeniusNorm/2) :
    Failure S M v := by
  refine f.imp id (fun small => lt_of_le_of_lt ?_ small)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobeniusNorm_nonneg _)
    (le.trans (half_le_self (frobeniusNorm_nonneg _))) 4) (by positivity)

theorem Budget.step (b : Budget V n t Ω ε M) (ne : 0 < S.card) (sub : S ⊆ V.sets t)
    (diff : ∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ V.sets t)
    {w : G} (hw : w ∈ V.sets t) (nw : w ≠ 1) (f : Failure S M w) :
    ∃ v ∈ V.sets (100*n^2*t), v ≠ 1 ∧
      (M v-1).frobeniusNorm ≤ (M w-1).frobeniusNorm/2 := by
  have sp : 0 < (M w-1).frobeniusNorm := lt_of_lt_of_le (by norm_num) (b.floor hw nw)
  obtain ⟨g,U,L,a⟩ := sample V b.model b.large (b.sub hw) sp b.pos b.room
  rcases f with miss | small
  · obtain ⟨y,hy,ny,c,hc,le⟩ := phase_failure b.model (sub.trans b.sub) miss (gram L)
    apply contraction b a hw nw (sub hy) ny hc
    linarith only [le,gram_bound L a.norm a.op,
      show 0 ≤ (n:ℝ)*(M w-1).frobeniusNorm by positivity]
  · obtain ⟨y,hy,ny,le⟩ := Squeeze.slow_letter b.model a b.np b.fine ne b.sub sub diff small
    exact contraction b a hw nw hy ny norm_one le

end BabaiDiameter.Motion
