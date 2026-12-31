import BabaiDiameter.LogLog.LocalDepthParameters
import BabaiDiameter.LogLog.LocalDepthSection
import BabaiDiameter.LogLog.LocalDepthChief
import BabaiDiameter.LogLog.SolubleSections

/-! A local volume bound controls the derived length of a soluble section.
All group-order estimates in the proof refer to bounded-exponent sections
of the truncated quotient, even when the original ball is very sparse. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Subgroup

namespace LocalDepth

variable {J : Type} [Group J] [Finite J] {Z : ℕ} {V : BallSystem J} {b : ℝ}

omit [Finite J] in
theorem generators_at (large : 10^30 ≤ Z) (bp : 0 < b)
    (gen : Subgroup.closure (V.sets b : Set J) = ⊤)
    (vol : log ((V.sets (b * (Z:ℝ)^(10^12:ℕ))).card : ℝ) ≤ Z)
    (i : ℕ) (hi : i ≤ truncation Z) : Few (Subgroup.derivedSeries J i) (generators Z) := by
  have nn (k : ℕ) : 0 ≤ radius Z b k := by unfold radius; positivity
  apply (small_of_volume large bp vol hi).few (nn i)
  induction i with
  | zero =>
    rw [Subgroup.derivedSeries_zero]
    exact ⟨_,gen,Finset.coe_subset.mpr (V.mono (start_room large bp))⟩
  | succ i ih =>
    rw [Subgroup.derivedSeries_succ]
    exact (small_of_volume large bp vol hi).next bp.le (nn i) (next_room bp i) gen
      (ih (Nat.le_of_succ_le hi))

omit [Finite J] in
theorem truncate {L j : ℕ} (few : ∀ i < j, Few (Subgroup.derivedSeries J i) L) :
    Tower (J ⧸ Subgroup.derivedSeries J j) j L := by
  let q := QuotientGroup.mk' (Subgroup.derivedSeries J j)
  have onto : Function.Surjective q := QuotientGroup.mk'_surjective _
  constructor
  · rw [← Subgroup.map_derivedSeries_eq onto,Subgroup.map_eq_bot_iff]
    exact (QuotientGroup.ker_mk' _).ge
  · intro i h
    rw [← Subgroup.map_derivedSeries_eq onto]
    exact (few i h).map q

omit [Finite J] in
theorem stabilization [Group.IsSolvable J] {j k : ℕ} (lt : k < j)
    (early : Subgroup.derivedSeries (J ⧸ Subgroup.derivedSeries J j) k = ⊥) :
    Subgroup.derivedSeries J j = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective _),
    Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at early
  have trivial : Subgroup.derivedSeries J k = ⊥ := by
    by_contra ne
    have back := early.trans (Subgroup.derivedSeries_antitone J (show k+1 ≤ j from lt))
    rw [Subgroup.derivedSeries_succ] at back
    exact (Group.IsSolvable.commutator_lt_of_ne_bot ne).not_ge back
  exact bot_unique ((Subgroup.derivedSeries_antitone J lt.le).trans trivial.le)

theorem Tower.finish {H K : Type} [Group H] [Finite H] [Field K] [Group.IsSolvable J]
    {n : ℕ} (t : Tower J (truncation Z) (generators Z)) (lin : LinearDepthInput)
    (ρ : H →* Matrix (Fin n) (Fin n) K) (inj : Function.Injective ρ)
    (f : H →* J) (onto : Function.Surjective f) (large : 10^30 ≤ Z) (dim : n ≤ 2 ^ Z) :
    Subgroup.derivedSeries J (actionDepth Z + (classDepth Z + 1)) = ⊥ := by
  rw [← Layers.top,Layers.add,Layers.top]
  exact t.nilpotent ρ inj f onto dim (t.cuts lin (action_room large)) (class_room large)

end LocalDepth

open LocalDepth

theorem local_depth (lin : LinearDepthInput) {H J K : Type} [Group H] [Finite H]
    [Group J] [Finite J] [Group.IsSolvable J] [Field K] {n Z : ℕ}
    (ρ : H →* Matrix (Fin n) (Fin n) K) (inj : Function.Injective ρ)
    (f : H →* J) (onto : Function.Surjective f) (large : 10^30 ≤ Z) (dim : n ≤ 2 ^ Z)
    (V : BallSystem J) {b : ℝ} (bp : 0 < b)
    (gen : Subgroup.closure (V.sets b : Set J) = ⊤)
    (vol : log ((V.sets (b * (Z:ℝ)^(10^12:ℕ))).card : ℝ) ≤ Z) :
    Subgroup.derivedSeries J ⌈(10^11:ℝ) * log (Z:ℝ)⌉₊ = ⊥ := by
  let q := QuotientGroup.mk' (Subgroup.derivedSeries J (truncation Z))
  have tower := LocalDepth.truncate (j:=truncation Z)
    (fun i hi => generators_at large bp gen vol i hi.le)
  have surj : Function.Surjective (q.comp f) := (QuotientGroup.mk'_surjective _).comp onto
  exact stabilization (depth_room large) (tower.finish lin ρ inj (q.comp f) surj large dim)

/-- The local derived length estimate with the finite-field bound instantiated. -/
theorem local_depth_full {H J K : Type} [Group H] [Finite H]
    [Group J] [Finite J] [Group.IsSolvable J] [Field K] {n Z : ℕ}
    (ρ : H →* Matrix (Fin n) (Fin n) K) (inj : Function.Injective ρ)
    (f : H →* J) (onto : Function.Surjective f) (large : 10^30 ≤ Z) (dim : n ≤ 2 ^ Z)
    (V : BallSystem J) {b : ℝ} (bp : 0 < b)
    (gen : Subgroup.closure (V.sets b : Set J) = ⊤)
    (vol : log ((V.sets (b * (Z:ℝ)^(10^12:ℕ))).card : ℝ) ≤ Z) :
    Subgroup.derivedSeries J ⌈(10^11:ℝ) * log (Z:ℝ)⌉₊ = ⊥ :=
  local_depth (fun _ _ _ _ _ _ _ _ _ _ => linear_depth) ρ inj f onto large dim V bp gen vol

end BabaiDiameter.LogLog
