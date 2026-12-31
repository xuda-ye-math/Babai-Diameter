import BabaiDiameter.LogLog.BridgeUnitarySeparation

/-! Compress a separating projection to a local unitary model with a controlled isometric lift. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix
open scoped Classical ComplexOrder

set_option maxRecDepth 4096 in
open Compression in
theorem compress {s : Scales} {x : Stage s} (a : Active x)
    (big : s.bStar ≤ x.base) (sep : ¬(∀ b, b < 2*a.N.m → ∃ g : x.f.Q, g ≠ 1 ∧
      ‖a.U g (a.v x.v)-a.v x.v‖ ≤ a.N.R^(1/8:ℝ) ∧
        (a.p.err b g ≤ √x.base/a.N.R^90 ∨
          √(hs2 ((a.U g).toContinuousLinearMap.comp (a.p.P b)+a.p.P b)) ≤ √x.base/a.N.R^90))) :
    ∃ (I J : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (_ : Fintype J) (_ : DecidableEq J) (U : x.f.Q →* Matrix J J ℂ)
      (W : Matrix J I ℂ) (M : x.f.Q → Matrix I I ℂ),
      (∀ g, U g ∈ unitaryGroup J ℂ) ∧ Wᴴ*W=1 ∧ LocalModel (x.balls.sets s.R) 3 M ∧
      (Fintype.card I:ℝ)*s.J ≤ exp 600*x.base ∧ x.base/(s.R:ℝ)^181 ≤ Fintype.card I ∧
      (∀ g ∈ x.balls.sets (s.R:ℝ), (U g*W-W*M g).frobeniusNorm ≤ 10*√x.base/(s.R:ℝ)^250) ∧
      (∀ g ∈ x.balls.sets ((s.R:ℝ)^(1/8:ℝ)), g ≠ 1 → ∀ ζ : ℂ, ‖ζ‖=1 →
        √x.base/(s.R:ℝ)^90 < (U g*W-ζ • W).frobeniusNorm) := by
  obtain ⟨J,f,eq,U,Q,uni,proj,rank,comm,phase⟩ := chosen a sep
  obtain ⟨W,iso,rangeW⟩ := proj.exists_isometry
  have pos : 0 < x.base :=
    (mul_pos (log_pos (by norm_num : (1:ℝ) < 2)) (rpow_pos_of_pos s.Wp _)).trans_le big
  have far : ∀ g ∈ x.balls.sets ((s.R:ℝ)^(1/8:ℝ)), g ≠ 1 → ∀ ζ : ℂ, ‖ζ‖=1 →
      √x.base/(s.R:ℝ)^90 < (U g*W-ζ • W).frobeniusNorm := by
    intro g hg ng ζ u
    rw [←phase_eq iso rangeW]
    exact phase g hg ng ζ u
  have lower := dim pos uni iso far
  have ne : 0 < (Fintype.card (Fin Q.rank):ℝ) :=
    (div_pos pos (pow_pos s.Rp _)).trans_le lower
  let : Nonempty (Fin Q.rank) := Fintype.card_pos_iff.mp (Nat.cast_pos.mp ne)
  obtain ⟨M,modl,le⟩ := model iso rangeW uni (x.balls.one s.Rp.le)
    (fun _ h => x.balls.inv h)
  refine ⟨Fin Q.rank,J,inferInstance,inferInstance,inferInstance,f,eq,U,W,M,uni,iso,
    modl,?_,lower,?_,far⟩
  · rwa [Fintype.card_fin]
  · intro g hg
    apply (le g).trans
    apply (mul_le_mul_of_nonneg_left (comm g hg) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (sqrt_nonneg _)) (pow_nonneg s.Rp.le _)

end BabaiDiameter.LogLog.Bridge.Active
