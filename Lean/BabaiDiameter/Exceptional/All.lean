import BabaiDiameter.Exceptional.Cases
import BabaiDiameter.Exceptional.DiagramOrders
import BabaiDiameter.Exceptional.LargeModel
import BabaiDiameter.Exceptional.LargeRoot
import BabaiDiameter.Exceptional.Orders
import BabaiDiameter.Exceptional.ReeOrders
import BabaiDiameter.Exceptional.ReeSmall
import BabaiDiameter.Exceptional.SmallModel
import BabaiDiameter.Exceptional.Suzuki
import BabaiDiameter.Exceptional.SuzukiModel

/-! Both quantitative estimates on every exceptional branch of the classification. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open TauCeti CFSG.Blueprint

theorem families : Families where
  g2 := by
    intro q v _ _ _
    have h := g2_model q v
    exact (order_g2 h).estimates q.prime_p q.exponent_pos
      (ordinary (τ:=.G2) h.2)
  f4 := by
    intro q v _ _ _
    have h := f4_model q v
    exact (order_f4 h).estimates q.prime_p q.exponent_pos
      (ordinary (τ:=.F4) h.2)
  e6 := by
    intro q v _ _ _
    have h := e6_model q v
    exact (order_e6 h).estimates q.prime_p q.exponent_pos
      (ordinary (τ:=.E6) h.2)
  e7 := by
    intro q v _ _ _
    have h := e7_model q v
    exact (order_e7 h).estimates q.prime_p q.exponent_pos
      (ordinary (τ:=.E7) h.2)
  e8 := by
    intro q v _ _ _
    have h := e8_model q v
    exact (order_e8 h).estimates q.prime_p q.exponent_pos
      (ordinary (τ:=.E8) h.2)
  twistedE6 := by
    intro q v _ _ _
    have h := twistede6_model q v
    exact (order_twistede6 h).estimates q.prime_p q.exponent_pos
      (twisted_growth (t:=.E6) q.prime_p q.exponent_pos h.2)
  triality := by
    intro q v _ _ _
    have h := trialityd4_model q v
    exact (order_trialityd4 h).estimates q.prime_p q.exponent_pos
      (twisted_growth (t:=.D4) q.prime_p q.exponent_pos h.2)
  suzuki := by
    intro a v _ _ _
    have h := suzuki_model a v
    have hf : 1 ≤ 2*a+1 := by omega
    exact (order_suzuki hf h).estimates Nat.prime_two hf
      (sz_growth h)
  reeG2 := by
    intro a v _ _ _
    have h := small_model a v
    have hf : 1 ≤ 2*a+1 := by omega
    exact (order_twistedg2 hf h).estimates Nat.prime_three hf
      (small_growth h)
  reeF4 := by
    intro a v _ _ _
    have h := large_model a v
    have hf : 1 ≤ 2*a+1 := by omega
    exact (order_twistedf4 hf h).estimates Nat.prime_two hf
      (large_growth h large_root)

end BabaiDiameter.Exceptional
