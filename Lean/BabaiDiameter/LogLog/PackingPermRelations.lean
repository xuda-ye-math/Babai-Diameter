import BabaiDiameter.LogLog.PackingPermTranslate

/-! Short relations on the selected subgroup move few active points. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Permutations

private theorem rescale {B n d : ℝ} (bp : 2 ≤ B) (dn : 0 ≤ d)
    (room : d ≤ n*B) {k l : ℕ} (ex : k+1 ≤ l) :
    2*B^k ≤ B^l ∧ d/B^l ≤ n/B^k := by
  have b1 : 1 ≤ B := by linarith only [bp]
  have b0 := zero_lt_one.trans_le b1
  have le := pow_le_pow_right₀ b1 ex
  constructor
  · rw [pow_succ'] at le
    exact (mul_le_mul_of_nonneg_right bp (pow_nonneg b0.le k)).trans le
  · apply (div_le_div_of_nonneg_left dn (pow_pos b0 _) le).trans
    rw [pow_succ',div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ b0).mpr room) (pow_nonneg b0.le _)

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] (p : G →* Equiv.Perm I)

private theorem moves {Ω : Finset I} (u : stabilizer p Ω) :
    (univ.filter fun i => action p Ω u i ≠ i).card ≤
      (univ.filter fun i => p u.val i ≠ i).card := by
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hi).2 ?_⟩
  exact Subtype.ext ((action_val p u i).trans h)

theorem restrict_relations {A : Finset G} {B : ℝ} (bp : 10^30 ≤ B) {t : ℕ}
    (rel : ∀ g ∈ ball A (B^3000000), g ∈ Layers.term (⊤ : Subgroup G) t →
      ((univ.filter fun i => p g i ≠ i).card:ℝ) ≤ (Fintype.card I:ℝ)/B^3000000)
    {Ω : Finset I} (room : (Fintype.card I:ℝ) ≤ Ω.card*B)
    {U : Finset (stabilizer p Ω)} (short : ∀ u ∈ U, u.val ∈ ball A 2) :
    ∀ u ∈ ball U (B^2000001), u ∈ Layers.term (⊤ : Subgroup (stabilizer p Ω)) t →
      ((univ.filter fun i => action p Ω u i ≠ i).card:ℝ) ≤
        (Fintype.card Ω:ℝ)/B^2000001 := by
  intro u hu mem
  have b : 2 ≤ B := by linarith only [bp]
  obtain ⟨len,rate⟩ := rescale b (Nat.cast_nonneg _) room
    (by decide : 2000001+1 ≤ 3000000)
  have hu' := Vtlean.NonVN.transport (stabilizer p Ω).subtype (by norm_num : (0:ℝ) ≤ 2)
    (by positivity) short hu
  have inc : (Layers.term (⊤ : Subgroup (stabilizer p Ω)) t).map
      (stabilizer p Ω).subtype ≤ Layers.term ⊤ t := by
    rw [Layers.map]
    exact Layers.mono le_top _
  rw [Fintype.card_coe]
  exact (Nat.cast_le.mpr (moves p u)).trans
    ((rel u.val (ball_mono len hu') (inc ⟨u,mem,rfl⟩)).trans rate)

end Permutations

end BabaiDiameter.LogLog.Packing
