import BabaiDiameter.LogLog.SlenderTableRadius

/-! A commuting subtable bound controls the loss for a small difference subgroup. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

theorem slender_table {s : Scales} (w : World s) {cut : Cutoff s.a.A s.P} {x : Stage s}
    (st : x.Stalled cut s.count) (big : s.bStar ≤ x.base)
    (commuting : ∀ Y : Finset x.f.Q, Y.Nonempty →
      Y ⊆ x.balls.sets ((s.R:ℝ)^(0.004:ℝ)) →
      (∀ a ∈ Y, ∀ b ∈ Y, Commute a b) → log (Y.card:ℝ) ≤ x.base/s.W^20)
    (S : Finset x.f.Q) (ne : S.Nonempty)
    (sub : S ⊆ x.balls.sets ((s.R:ℝ)^(0.003:ℝ)))
    (sm : Small s.B (Subgroup.closure (Depth.diff S:Set x.f.Q))) :
    log (S.card:ℝ) ≤ x.base/s.W^3 := by
  obtain ⟨b⟩ := Tables.rates w
  have ap := (Real.rpow_pos_of_pos s.Rp (0.003:ℝ)).le
  have fit := Real.rpow_le_rpow_of_exponent_le s.R1 (by norm_num : (0.003:ℝ) ≤ 0.08)
  have mem := sub.trans (x.balls.mono ((Tables.radius fit).trans_eq (pow_one _).symm))
  obtain ⟨D,ds,dn,mass,sol⟩ := w.short_depth st big S ne mem sm
  let H := Subgroup.closure (Depth.diff D:Set x.f.Q)
  let V := (x.balls.dilate ap).restrict H
  obtain ⟨Y,card,yn,ys,pair⟩ := Tables.translate x.balls H ap D dn (ds.trans sub)
    Subgroup.subset_closure
  have test := Tables.short b ap H w st fit
  have bp := (Depth.Initial.base w.large big).1.le
  refine Slender.loss bp mass ?_
  rw [←card]
  exact Slender.bound w b V (Tables.inside H sol) test
    (div_nonneg bp (pow_nonneg s.Wp.le _)) (Slender.restrict b commuting H ap) Y yn ys pair

end BabaiDiameter.LogLog.Packing
