import BabaiDiameter.LogLog.PackingOrbitPoint
import BabaiDiameter.LogLog.PackingOrbitSeed

/-! A translate of a short list can avoid any sufficiently small set
if all the listed points have large orbits. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing.Orbit
open Subgroup Equiv Real Finset Depth.Normalizer
variable {I : Type} [Finite I] {K : Subgroup (Perm I)} {r : ℕ}

private theorem uniform_point (x : I) (y : I) (large : r ≤ (block K x).ncard)
    (rp : 0 < r) : (unif K).pr (fun g => g.val x = y) ≤ 1/(r:ℝ) := by
  by_cases h : ∃ u ∈ K, u x = y
  · obtain ⟨u,hu,rfl⟩ := h
    let f : {g : K // g.val x = u x} → hold K {x} := fun g =>
      ⟨u⁻¹*g.val.val,hold_single.mpr ⟨K.mul_mem (K.inv_mem hu) g.val.property,
        Perm.inv_eq_iff_eq.mpr g.property⟩⟩
    have inj : Function.Injective f := fun a b e =>
      Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val e)))
    have card := Nat.card_le_card_of_injective f inj
    have le := Nat.mul_le_mul card large
    rw [mul_comm (Nat.card (hold K {x})),block_mul] at le
    rw [pr_unif',div_le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_pos.mpr rp),one_mul]
    exact_mod_cast le
  · have zero : (unif K).pr (fun g => g.val x = y) = 0 :=
      Law.pr_eq_zero_iff.mpr fun g _ eq => h ⟨g.val,g.property,eq⟩
    rw [zero]
    positivity

theorem avoid [DecidableEq I] (S U : Finset I)
    (large : ∀ x ∈ S, r ≤ (block K x).ncard) (fit : S.card * U.card < r) :
    ∃ g ∈ K, Disjoint U (S.image (g : I → I)) := by
  let μ := unif K
  have rp : 0 < r := (Nat.zero_le _).trans_lt fit
  let bad (g : K) := ∃ x ∈ S, ∃ y ∈ U, g.val x = y
  have bound : μ.pr bad ≤ S.card * (U.card * (1/(r:ℝ))) := by
    refine μ.pr_exists_mem_le_card_mul S fun x hx => ?_
    exact μ.pr_exists_mem_le_card_mul U fun y _ => uniform_point x y (large x hx) rp
  have small : μ.pr bad < 1 := by
    apply bound.trans_lt
    rw [← mul_assoc,mul_one_div,div_lt_one (Nat.cast_pos.mpr rp)]
    exact_mod_cast fit
  have pos : 0 < μ.pr (fun g => ¬bad g) := by rw [Law.pr_not]; linarith only [small]
  obtain ⟨g,_,hg⟩ := Law.pr_pos_iff.mp pos
  refine ⟨g.val,g.property,Finset.disjoint_left.mpr ?_⟩
  intro y hy inS
  obtain ⟨x,hx,eq⟩ := mem_image.mp inS
  exact hg ⟨x,hx,y,hy,eq⟩

end BabaiDiameter.LogLog.Packing.Orbit
