import BabaiDiameter.LogLog.WorldChains
import BabaiDiameter.LogLog.Amplification

/-! Use a separate amplification for arguments that require a
macroscopic proportion of the space to move. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales}

structure StrongModel (f : Frame s) where
  I : Type
  [ft : Fintype I]
  [dec : DecidableEq I]
  [ne : Nonempty I]
  M : f.Q → Matrix I I ℂ
  two : 2 ≤ Fintype.card I
  dim : log (2*(Fintype.card I:ℝ)) ≤ 10^250*s.W
  model : LocalModel (f.V.sets ((s.P:ℝ)^100000)) (1/(s.P:ℝ)^10000) M
  gap : Gap (f.V.sets ((s.P:ℝ)^100000)) (1/2) M

attribute [instance] StrongModel.ft StrongModel.dec StrongModel.ne

namespace World
variable (w : World s) (f : Frame s)
include w

theorem amplified : Nonempty (StrongModel f) := by
  obtain ⟨I,ft,dec,ne,M,two,dim,model,gap⟩ :=
    scaled_amplify w.large f.V (w.q f).N (w.lower f) (w.upper f) (w.q f).localModel (w.q f).gap
  exact ⟨I,M,two,dim,model,gap⟩

variable {f}

theorem dimension (a : StrongModel f) : log (2*(Fintype.card a.I:ℝ)) ≤ s.q^2*s.W :=
  a.dim.trans (mul_le_mul_of_nonneg_right
    ((w.big (by decide)).trans (le_self_pow₀ s.q1 (by decide))) s.Wp.le)

theorem data (a : StrongModel f) : Exclude.Data s f.V a.M := by
  have sub := f.V.mono (pow_le_pow_right₀ s.P1 (by decide : 10000 ≤ 100000))
  obtain ⟨p,g⟩ := gap_half a.model a.gap
  exact Exclude.data (f.volume.trans s.XY) (w.dimension a)
    (a.model.shrink (f.V.one (by positivity)) (fun _ h => f.V.inv h) sub le_rfl)
    (p.mono sub (by norm_num)) a.two (fun x h n => g x (sub h) n)

theorem normal (f : Frame s) (J : Subgroup f.Q) (n : J.Normal)
    (small : (Small s.B J ∧ Controlled f.V ((s.P:ℝ)^30) J) ∨
      ∀ x ∈ J, x ∈ f.V.sets ((s.P:ℝ)^30)) : J = ⊥ := by
  obtain ⟨a⟩ := w.amplified f
  exact (w.data a).normal w.ready f.gen f.reduced.trivial_centralizer small

end World
end BabaiDiameter.LogLog
