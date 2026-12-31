import BabaiDiameter.LogLog.HighResolution
import BabaiDiameter.LogLog.LowResolution

/-! Each stalled stage admits a charged successor. Together with the
elementary moves this contradicts the uniform budget for prefixes. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

theorem successor {w : World s} {r : Rates s} (funds : Low.Funds w r)
    (cut : Cutoff s.a.A s.P) (x : Stage s) (st : x.Stalled cut s.count) :
    r.Resolves w cut x := by
  rcases le_total x.b s.bStar with small|big
  · exact (w.low st small).resolve funds st.ready
  exact Bridge.resolve w r st (big.trans x.base_lower)

theorem no_counterexample {w : World s} {r : Rates s} (funds : Low.Funds w r) : False := by
  obtain ⟨cut⟩ := s.cutoff
  exact Bill.eliminate w.chains w.log_count w.exclude (r.bound w) cut (successor funds cut)

end BabaiDiameter.LogLog
