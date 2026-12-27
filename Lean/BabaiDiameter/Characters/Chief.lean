import BabaiDiameter.Characters.Separation
import BabaiDiameter.Characters.Existence
import BabaiDiameter.Eigen.Induction

/-! The linear group bound makes a derived term centralize all chief factors. -/
set_option autoImplicit false
namespace BabaiDiameter.Characters
open Module Submodule
variable {A G K : Type*} [Group A] [Group G] [Field K]

open Subgroup Real Length
variable [Finite G] [Group.IsSolvable G] {x : ℝ}

theorem chief (p : Prior x) {D : Subgroup G} (m : Layers.Minimal D)
    (le : log (Nat.card D) ≤ x) :
    Subgroup.derivedSeries G (phase x) ≤ centralizer (D : Set G) := by
  have : D.Normal := m.normal
  have : IsMulCommutative D := m.abelian
  have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr m.nonzero
  obtain ⟨q,pr,killed⟩ := m.elementary
  have : Fact q.Prime := ⟨pr⟩
  let F := AlgebraicClosure (ZMod q)
  let σ : G →* MulAut D := MulAut.conjNormal
  obtain ⟨U,sub,nz,h,irr⟩ := Eigen.minimal (act σ F) (nonzero q killed) (stable _)
  have : Nontrivial U := finrank_pos_iff.mp (one_le_finrank_iff.mpr nz)
  have fit : (finrank F U:ℝ) ≤ 1+2*x := by linarith only [dimension sub,le]
  exact (Eigen.linear p fit irr).trans (central sub h m nz)

theorem descend (p : Prior (log (Nat.card G))) :
    Layers.Cuts (Subgroup.derivedSeries G (phase (log (Nat.card G)))) := by
  apply Layers.cuts_of_sections
  intro N n D m
  have onto := QuotientGroup.mk'_surjective N
  rw [Subgroup.map_derivedSeries_eq onto]
  apply chief p m
  exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (D.card_le_card_group.trans (Nat.card_le_card_of_surjective _ onto)))

theorem step (p : Prior (log (Nat.card G))) :
    Subgroup.derivedSeries G (Length.total (log (Nat.card G))) = ⊥ := by
  have a := Layers.card_log G
  exact later (Layers.cut_end (descend p) (rest_fit a)) (budget_fit a)

end BabaiDiameter.Characters
