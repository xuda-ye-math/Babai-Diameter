import BabaiDiameter.LogLog.PackingColumnsRestrict
import BabaiDiameter.LogLog.PackingColumnsMark

/-! A packing estimate for large matrix entries. Record a common pattern
of exceptional blocks, then apply the permutation bound on the remaining blocks. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

open Clusters Finset

set_option maxRecDepth 4096 in
theorem columns (orbit : SmallBlocks.OrbitBound) (walk : SmallBlocks.WalkBound)
    {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Nonempty I]
    (p : G →* Equiv.Perm I) (A : Finset G) {B : ℝ} (bp : 10^30 ≤ B)
    (size : log (Fintype.card I) ≤ B) {t : ℕ} (dep : (2:ℝ)^t ≤ B)
    (rel : ∀ g ∈ ball A (B^2000001), g ∈ Layers.term (⊤ : Subgroup G) t →
      ((Finset.univ.filter fun i => p g i ≠ i).card:ℝ) ≤ (Fintype.card I:ℝ)/B^2000001)
    (prescribed : ∀ E : Finset G, E ⊆ A → E.Nonempty → ∀ S : Finset I,
      (∀ x ∈ E, ∀ y ∈ E, ∀ i ∈ S, p x i = p y i) →
      log (E.card:ℝ)+10^25*(S.card:ℝ) ≤ log (A.card:ℝ))
    (F : I → I → ℝ) (nn : ∀ i j, 0 ≤ F i j) (_row : ∀ i, ∑ j, F i j = 1)
    (col : ∀ j, ∑ i, F i j = 1) (E : Finset G) (sub : E ⊆ A) (ne : E.Nonempty)
    (y : G) (hy : y ∈ A) :
    ((Finset.univ.filter fun i => ∃ j, 1/B^200 < F i j).card:ℝ) ≤
      log (A.card:ℝ)-log (E.card:ℝ) + (Fintype.card I:ℝ)/B^20 +
      B^3000*(unifOn E ne).ex (fun x => ∑ i, ∑ j, (F (p x i) j - F (p y i) j)^2) := by
  have b : 1000 ≤ B := by linarith only [bp]
  have bp' : 0 < B := by linarith only [b]
  let v (x : G) := p (x*y⁻¹)
  let c (x : G) := ∑ i, ∑ j, (F (p x i) j - F (p y i) j)^2
  have cost (x : G) : c x = ∑ i, ∑ j, (F (v x i) j - F i j)^2 := by
    rw [← Equiv.sum_comp (p y) (fun i => ∑ j, (F (v x i) j - F i j)^2)]
    have e (i : I) : v x (p y i) = p x i := by
      unfold v
      rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right]
    simp only [c,e]
  change ((high B F).card:ℝ) ≤ log (A.card:ℝ)-log (E.card:ℝ) +
    (Fintype.card I:ℝ)/B^20 + B^3000*(unifOn E ne).ex c
  have count : ((high B F).card:ℝ) ≤ ((area (family B F)).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (high_inside B F))
  by_cases em : (area (family B F)).card = 0
  · have low := log_le_log (Nat.cast_pos.mpr ne.card_pos) (Nat.cast_le.mpr (card_le_card sub))
    rw [em,Nat.cast_zero] at count
    have nonneg : 0 ≤ (unifOn E ne).ex c :=
      (unifOn E ne).ex_nonneg c fun _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    exact count.trans (add_nonneg (add_nonneg (sub_nonneg.mpr low)
      (by positivity)) (by positivity))
  have one : 1 ≤ ((area (family B F)).card:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero em)
  obtain ⟨D,R,re,rn,expense,bad,good⟩ := mark b size nn col E ne v c cost
  let C := family B F \ D
  have inc : C ⊆ family B F := sdiff_subset
  have pair : (C : Set (Finset I)).PairwiseDisjoint id :=
    Set.Pairwise.mono (coe_subset.mpr inc) (family_disjoint B F)
  obtain ⟨T,tr,tn,price,agree⟩ := fixed_blocks orbit walk p A bp dep rel pair
    (fun _ h => family_mem (inc h)) (fun _ h => family_bound b nn col (inc h))
    R (re.trans sub) rn y hy good
  have same : ∀ x ∈ T, ∀ z ∈ T, ∀ i ∈ (area (family B F)).image ((p y)⁻¹ : Equiv.Perm I), p x i = p z i := by
    intro x hx z hz i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have eq : v x a = v z a := by
      obtain ⟨S,hS,m⟩ := mem_biUnion.mp ha
      by_cases hm : S ∈ D
      · exact bad x (tr hx) z (tr hz) a (mem_biUnion.mpr ⟨S,hm,m⟩)
      · exact agree x hx z hz a (mem_biUnion.mpr ⟨S,mem_sdiff.mpr ⟨hS,hm⟩,m⟩)
    simpa only [v,map_mul,map_inv,Equiv.Perm.mul_apply] using eq
  have gain := prescribed T (tr.trans (re.trans sub)) tn _ same
  rw [card_image_of_injective _ ((p y)⁻¹ : Equiv.Perm I).injective] at gain
  have le : ((area C).card:ℝ) ≤ ((area (family B F)).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (area_mono inc))
  linarith only [one,count,gain,le,price,expense]

end BabaiDiameter.LogLog.Packing
