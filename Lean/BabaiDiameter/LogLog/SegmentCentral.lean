import BabaiDiameter.LogLog.LowAlternative
import BabaiDiameter.LogLog.SegmentLoss

/-! Applying a centralizer step to the displacement balls of a separating segment. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Bridge
variable {x : Stage s} {cut : Cutoff s.a.A s.P}
open scoped ComplexOrder MatrixOrder

open Screen
namespace Segment
variable (a : Segment x) (w : World s) (r : Rates s) (st : x.Stalled cut s.count)

include st

theorem advance {u l : ℝ} (up : 0 ≤ u) (room : u ≤ s.R)
    {y : x.f.Q} (hy : y ∈ x.balls.sets u) (ny : y ≠ 1)
    (pos : 0 < center x.balls u y) (small : l ≤ center x.balls u y/2)
    (loss : ∀ S : Finset x.f.Q, S.Nonempty → S ⊆ x.balls.sets u →
      Small s.B (Subgroup.closure (Depth.diff S:Set x.f.Q)) → log (S.card:ℝ) ≤ l)
    (pay : r.Paid w x y (center x.balls u y/2)) : r.Resolves w cut x := by
  refine r.intersect w st.ready x.balls up (x.balls.mono room) hy ny
    (div_pos pos (by norm_num)) ?_ pay
  intro E sub ne sm
  have le := (loss E ne (sub.trans (Finset.filter_subset _ _)) sm).trans small
  change _ + _ ≤ center x.balls u y
  linarith only [le]

include a
theorem large (many : ¬ Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10)) :
    r.Resolves w cut x := by
  by_contra deny
  unfold Thin at many
  push Not at many
  obtain ⟨z,hz,nz,bound⟩ := many
  have lo := (div_pos a.bp (by norm_num)).trans bound
  have upper := rpow_le_self_of_one_le s.R1 (by norm_num : (0.08:ℝ) ≤ 1)

  refine deny (advance w r st (rpow_pos_of_pos s.Rp _).le upper hz nz lo
    (by linarith only [bound,a.bp] : x.base/100 ≤ _) (a.weak_loss w r st deny)
    (r.plain_step w ?_))
  apply le_trans _ (by linarith only [r.high] : 1+20 ≤ r.A)
  apply fee_le (s.Jp.trans_le st.big) (div_pos lo (by norm_num)) (by norm_num)
  linarith only [bound,mul_le_mul_of_nonneg_left (add_one_le_exp 20) lo.le,x.base_lower,lo]

end Segment
end Bridge
end BabaiDiameter.LogLog
