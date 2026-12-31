import BabaiDiameter.LogLog.SegmentLossTransfer

/-! Apply the soluble packing estimate to the isometric embedding. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

namespace Loss

theorem table (a : Segment x) (w : World s) (st : x.Stalled cut s.count)
    (ρ : Matrix a.I a.I ℂ) (state : Quantum.State ρ) (cost : ν x*ρ.opNorm ≤ 1)
    {δ t : ℝ} (lo : 1/s.W^2 ≤ δ) (hi : δ ≤ 1)
    (tp : 0 ≤ t) (fit : t ≤ (s.R:ℝ)^(0.08:ℝ))
    (sep : ∀ z ∈ x.balls.sets (t*(s.R:ℝ)^(0.009:ℝ)), z ≠ 1 →
      δ + 1/(s.R:ℝ) ≤ ((a.M z-1)*CFC.sqrt ρ).frobeniusNorm)
    (S : Finset x.f.Q) (ne : S.Nonempty) (sub : S ⊆ x.balls.sets t)
    (sm : Small s.B (Subgroup.closure (Depth.diff S:Set x.f.Q))) :
    log (S.card:ℝ) ≤ 10^40*(Fintype.card a.I:ℝ)*(1+log (1/δ)) + x.base/s.W^4 := by
  obtain ⟨proj,rank,sigma,supp,_,test⟩ :=
    Bridge.embed a.U a.W a.iso a.M ρ state (near a ρ state cost)
  have inside := x.balls.mono (Packing.Tables.within fit)
  refine Packing.table w st a.big a.U a.uni _ _ proj sigma supp
    (Nat.one_le_cast.mpr Fintype.card_pos) (le_of_eq (congrArg Nat.cast rank))
    (dimension a) lo hi tp fit ?_ ?_ S ne sub sm
  · exact fun z hz => (test z (inside hz)).1
  intro z hz nz
  exact le_of_add_le_add_right ((sep z hz nz).trans (test z (inside hz)).2.2)

end Loss
end BabaiDiameter.LogLog.Bridge.Segment
