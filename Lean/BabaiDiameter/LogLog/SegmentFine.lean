import BabaiDiameter.LogLog.SegmentFineBounds

/-! A small difference subgroup costs little in a separating segment. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical

theorem fine_loss {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}
    (a : Segment x) (w : World s) (st : x.Stalled cut s.count)
    (σ : Matrix a.J a.J ℂ) (state : Quantum.State σ) (supp : a.W*a.Wᴴ*σ=σ)
    (cost : x.base*σ.opNorm ≤ (s.R:ℝ)^201)
    (coef : ∀ z ∈ x.balls.sets ((s.R:ℝ)^(0.05:ℝ)), z ≠ 1 → ‖(σ*a.U z).trace‖ ≤ 1/s.W^40)
    (S : Finset x.f.Q) (ne : S.Nonempty)
    (sub : S ⊆ x.balls.sets ((s.R:ℝ)^(0.003:ℝ)))
    (sm : Small s.B (Subgroup.closure (Depth.diff S:Set x.f.Q))) :
    log (S.card:ℝ) ≤ x.base/s.W^3 := by
  refine Packing.slender_table w st a.big ?_ S ne sub sm
  intro Y yn ys comm
  have wp : 10^30 ≤ s.W := Packing.Tables.width w (by decide)
  have rp := (rpow_pos_of_pos s.Rp (0.004:ℝ)).le
  obtain ⟨proj,rank⟩ := Transfer.projection a.W a.iso
  have dim : ((a.W*a.Wᴴ).rank : ℝ) ≤ x.base := by
    rw [rank]
    exact Fine.dimension a w
  have test (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) (ne : y ≠ z) :
      ‖(σ*a.U (y⁻¹*z)).trace‖ ≤ 1/s.W^40 := by
    apply coef
    · exact x.balls.mono (Fine.pair s) (x.balls.mul rp rp (x.balls.inv (ys hy)) (ys hz))
    · exact fun eq => ne (inv_mul_eq_one.mp eq)
  obtain ⟨D,r,d,off⟩ := Packing.slender_gram a.U a.uni _ σ proj state supp wp
    (Fine.width s) a.bp dim cost Y comm
    (fun y hy => Fine.almost a y (x.balls.mono (Fine.fit s) (ys hy))) test
  have : Nonempty ↥Y := yn.to_subtype
  simpa only [Fintype.card_coe] using
    Packing.slender_rank D wp (Fine.entropy a w) r d off

end BabaiDiameter.LogLog.Bridge.Segment
