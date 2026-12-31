import BabaiDiameter.LogLog.BridgeActiveIncrement

/-! A stalled stage admits a real road with the required entropy budget. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog

open Real Vtlean.NonVN Matrix
open scoped Classical

open Bridge

theorem World.path {s : Scales} (w : World s) {cut : Cutoff s.a.A s.P} {M : ℝ}
    {x : Stage s} (st : x.Stalled cut M) : Nonempty (Bridge.Active x) := by
  let N : Bridge.Scale := ⟨Active.increment x,s.R,s.m,Active.lower w st,
    Active.rad_large s,Active.m_pos s,Active.m_short s⟩
  obtain ⟨U,v,norm,motion⟩ := real_action x.f.view.action
  have step : CanStep N U (v x.v) := by
    refine can_step N U (v x.v) (x.balls.sets (N.R^1134)) (x.balls.sets (N.R^1154))
      (x.balls.one (pow_nonneg N.Rp.le _)) rfl ?_ ?_
    · intro g hg
      rw [motion]
      exact mem_motion.mp hg
    · intro g hg
      rw [motion] at hg
      exact mem_motion.mpr hg
  have sm : N.J ≤ x.base := Active.upper st
  obtain ⟨p⟩ := road step sm
  exact ⟨⟨N,rfl,rfl,sm,U,v,norm,motion,p⟩⟩

end BabaiDiameter.LogLog
