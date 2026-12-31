import BabaiDiameter.LogLog.SegmentSmall
import BabaiDiameter.LogLog.SegmentPlateau

/-! Either the path contracts or one separating segment resolves the stage. -/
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

include a st

theorem resolve : r.Resolves w cut x := by
  by_cases thin : Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10)
  · by_cases tiny : Thin x.balls ((s.R:ℝ)^(0.04:ℝ)) (x.base/(s.q*s.ℓ))
    · exact a.small w r st thin tiny
    · exact a.plateau w r st thin tiny
  exact a.large w r st thin

end Segment

set_option maxRecDepth 8192 in
theorem resolve (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (big : s.bStar ≤ x.base) : r.Resolves w cut x := by
  obtain ⟨a⟩ := w.path st
  by_cases miss : ∀ b, b < 2*a.N.m → ∃ g : x.f.Q, g ≠ 1 ∧
      ‖a.U g (a.v x.v)-a.v x.v‖ ≤ a.N.R^(1/8:ℝ) ∧
        (a.p.err b g ≤ √x.base/a.N.R^90 ∨
          √(hs2 ((a.U g).toContinuousLinearMap.comp (a.p.P b)+a.p.P b)) ≤ √x.base/a.N.R^90)
  · exact a.contract w r st big miss
  obtain ⟨I,J,i,d,n,j,e,U,W,M,uni,iso,model,rank,lower,near,sep⟩ := a.compress big miss
  let c : Segment x := ⟨big,I,J,U,W,M,uni,iso,model,rank,lower,near,sep⟩
  exact c.resolve w r st

end Bridge
end BabaiDiameter.LogLog
