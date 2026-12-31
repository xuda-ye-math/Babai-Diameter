import BabaiDiameter.LogLog.SolubleDepth
import Mathlib.GroupTheory.Frattini

/-! Soluble sections of matrix groups. The kernel of a minimal supplement
is contained in its Frattini subgroup. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog

open Real Subgroup Module

variable {H V K : Type*} [Group H] [Finite H] [Group V] [Field K]

theorem soluble_lift [Group.IsSolvable V] (f : H →* V) (onto : Function.Surjective f) :
    ∃ B : Subgroup H, Group.IsSolvable B ∧ Function.Surjective (f.comp B.subtype) := by
  let S := {B : Subgroup H | B.map f = ⊤}
  have ne : S.Nonempty := ⟨⊤,map_top_of_surjective _ onto⟩
  obtain ⟨B,hB⟩ := (Set.toFinite S).exists_minimal ne
  have image : B.map f = ⊤ := hB.1
  let g := f.comp B.subtype
  have sur : Function.Surjective g := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,range_subtype,image]
  have kg : g.ker ≤ frattini B := by
    unfold frattini Order.radical
    refine le_iInf₂ fun A c => ?_
    change IsCoatom A at c
    by_contra h
    have top := c.2 _ (show A < A ⊔ g.ker from le_sup_left.lt_of_not_ge fun le => h (le_sup_right.trans le))
    have all : A.map g = ⊤ := by
      have bot : g.ker.map g = ⊥ := (Subgroup.map_eq_bot_iff _).mpr le_rfl
      have q := congrArg (Subgroup.map g) top
      rwa [Subgroup.map_sup,bot,sup_bot_eq,map_top_of_surjective g sur] at q
    have small : A.map B.subtype ∈ S := by
      change (A.map B.subtype).map f = ⊤
      rw [map_map]
      exact all
    have lower := hB.2 small (Subgroup.map_subtype_le A)
    apply c.1
    apply top_unique
    intro x _
    obtain ⟨y,hy,eq⟩ := lower x.property
    exact (show y = x from Subtype.ext eq) ▸ hy
  have : Group.IsNilpotent (frattini B) := frattini_nilpotent
  refine ⟨B,Group.isSolvable_of_ker_le_range (frattini B).subtype g ?_,sur⟩
  rwa [range_subtype]

namespace Filtration

def action {d : ℕ} (ρ : H →* Matrix (Fin d) (Fin d) K) :
    H →* ((Fin d → K) ≃ₗ[K] (Fin d → K)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin d → K)).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ.toHomUnits)

omit [Finite H] in
theorem action_inj {d : ℕ} {ρ : H →* Matrix (Fin d) (Fin d) K} (inj : Function.Injective ρ) :
    Function.Injective (action ρ) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin d → K)).injective.comp
    (Matrix.GeneralLinearGroup.toLin.injective.comp
      (show Function.Injective ρ.toHomUnits from fun _ _ h => inj (congrArg Units.val h)))

theorem matrix_depth [Group.IsSolvable H] {d : ℕ}
    (ρ : H →* Matrix (Fin d) (Fin d) K) (inj : Function.Injective ρ) :
    Subgroup.derivedSeries H (Length.total d) = ⊥ := by
  let F := AlgebraicClosure K
  let ι := algebraMap K F
  let σ := (ι.mapMatrix (m:=Fin d)).toMonoidHom.comp ρ
  have i : Function.Injective σ := (Matrix.map_injective ι.injective).comp inj
  apply depth (action σ) (by positivity) _ (action_inj i)
  rw [finrank_pi,Fintype.card_fin]
  linarith [Nat.cast_nonneg (α:=ℝ) d]

end Filtration

theorem linear_depth {H V K : Type*} [Group H] [Finite H] [Group V] [Group.IsSolvable V]
    [Field K] [Finite K] {d : ℕ} (hd : 1 ≤ d)
    (ρ : H →* Matrix (Fin d) (Fin d) K) (inj : Function.Injective ρ)
    (f : H →* V) (onto : Function.Surjective f) :
    Subgroup.derivedSeries V ⌈(10^9:ℝ) * log (2*(d:ℝ))⌉₊ = ⊥ := by
  obtain ⟨B,hB,sur⟩ := soluble_lift f onto
  have h := Filtration.matrix_depth (ρ.comp B.subtype) (inj.comp B.subtype_injective)
  rw [← Subgroup.map_derivedSeries_eq sur,Length.later h (Filtration.total_bound hd),Subgroup.map_bot]

end BabaiDiameter.LogLog
