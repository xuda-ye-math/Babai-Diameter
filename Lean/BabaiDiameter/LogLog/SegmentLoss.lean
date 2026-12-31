import BabaiDiameter.LogLog.SegmentLossTable
import BabaiDiameter.LogLog.SegmentRich

/-! Weak and strong bounds on projection loss in a stalled segment. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

theorem weak_loss (a : Segment x) (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (deny : ¬ r.Resolves w cut x) (S : Finset x.f.Q) (ne : S.Nonempty)
    (sub : S ⊆ x.balls.sets ((s.R:ℝ)^(0.08:ℝ)))
    (sm : Small s.B (Subgroup.closure (Depth.diff S:Set x.f.Q))) :
    log (S.card:ℝ) ≤ x.base/100 := by
  obtain ⟨ρ,state,cost,sep⟩ := a.weak_state w r st deny
  refine le_trans ?_ (Loss.weak a w)
  refine Loss.table a w st ρ state cost le_rfl
    (Loss.fixed_error.trans (by norm_num)) (Real.rpow_nonneg s.Rp.le _) le_rfl
    ?_ S ne sub sm
  intro z hz nz
  rw [←Real.rpow_add s.Rp] at hz
  have e := Real.rpow_le_rpow_of_exponent_le s.R1
    (by norm_num : (0.08:ℝ)+0.009 ≤ 0.1)
  refine le_trans ?_ (sep z (x.balls.mono e hz) nz)
  exact (add_le_add le_rfl (Loss.small_error (s:=s))).trans_eq (by rw [←add_div]; norm_num)

theorem strong_loss (a : Segment x) (w : World s) (st : x.Stalled cut s.count)
    (thin : Screen.Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10))
    (S : Finset x.f.Q) (ne : S.Nonempty)
    (sub : S ⊆ x.balls.sets ((s.R:ℝ)^(0.041:ℝ)))
    (sm : Small s.B (Subgroup.closure (Depth.diff S:Set x.f.Q))) :
    log (S.card:ℝ) ≤ x.base/(2*(s.q*s.ℓ)) := by
  obtain ⟨ρ,state,cost,sep⟩ := a.strong_state w thin
  refine le_trans ?_ (Loss.strong a w)
  refine Loss.table a w st ρ state cost Loss.fixed_error (by norm_num)
    (Real.rpow_nonneg s.Rp.le _) (Real.rpow_le_rpow_of_exponent_le s.R1 (by norm_num))
    ?_ S ne sub sm
  intro z hz nz
  rw [←Real.rpow_add s.Rp,show (0.041:ℝ)+0.009 = 0.05 by norm_num] at hz
  have unit := a.localModel.unitary z
    (x.balls.mono (Real.rpow_le_self_of_one_le s.R1 (by norm_num : (0.05:ℝ) ≤ 1)) hz)
  refine le_trans ?_ (Loss.trace_gap state unit (sep z hz nz))
  linarith only [(Loss.small_error (s:=s)).trans Loss.fixed_error]

end BabaiDiameter.LogLog.Bridge.Segment
