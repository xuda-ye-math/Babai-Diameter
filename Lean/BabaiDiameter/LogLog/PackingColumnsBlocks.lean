import BabaiDiameter.LogLog.PackingColumnsGeometry

/-! Retain components containing a large entry. A permutation which fails
to preserve one of them incurs a definite squared displacement on that component. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

namespace Clusters
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {B : ℝ} {F : I → I → ℝ}

noncomputable def high (B : ℝ) (F : I → I → ℝ) : Finset I :=
  univ.filter fun i => ∃ j, 1/B^200 < F i j

noncomputable def family (B : ℝ) (F : I → I → ℝ) : Finset (Finset I) :=
  (high B F).image (block B F)

def area (C : Finset (Finset I)) := C.biUnion id

noncomputable def marked (C : Finset (Finset I)) (v : Equiv.Perm I) : Finset (Finset I) :=
  C.filter fun S => ¬∀ i ∈ S, v i ∈ S

omit [Fintype I] in
theorem area_mono {C D : Finset (Finset I)} (h : C ⊆ D) : area C ⊆ area D := by
  intro z hz
  obtain ⟨S,hS,a⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨S,h hS,a⟩

theorem family_disjoint (B : ℝ) (F : I → I → ℝ) : (family B F : Set (Finset I)).PairwiseDisjoint id := by
  intro S hS T hT ne
  obtain ⟨x,_,rfl⟩ := mem_image.mp hS
  obtain ⟨y,_,rfl⟩ := mem_image.mp hT
  exact disjoint_left.mpr fun _ hx hy => ne (block_eq hx hy)

theorem family_mem {S : Finset I} (h : S ∈ family B F) : S.Nonempty := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact ⟨x,mem_block.mpr (Relation.EqvGen.refl _)⟩

set_option maxRecDepth 4096 in
theorem family_bound (bp : 1000 ≤ B) (nn : ∀ i j, 0 ≤ F i j)
    (col : ∀ j, ∑ i, F i j = 1) {S : Finset I} (h : S ∈ family B F) :
    (S.card:ℝ) ≤ 2*B^200 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj⟩ := (mem_filter.mp hx).2
  exact small bp nn col x j hj

theorem high_inside (B : ℝ) (F : I → I → ℝ) : high B F ⊆ area (family B F) :=
  fun _ hx => mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,mem_block.mpr (Relation.EqvGen.refl _)⟩

theorem family_card (B : ℝ) (F : I → I → ℝ) :
    (family B F).card ≤ (area (family B F)).card :=
  card_image_le.trans (card_le_card (high_inside B F))

set_option maxRecDepth 4096 in
theorem exit_cost (bp : 0 < B) {S : Finset I} {v : Equiv.Perm I}
    (h : S ∈ marked (family B F) v) :
    1 ≤ B^1000 * ∑ i ∈ S, ∑ j, (F (v i) j - F i j)^2 := by
  obtain ⟨hS,fail⟩ := mem_filter.mp h
  push Not at fail
  obtain ⟨z,hz,nz⟩ := fail
  obtain ⟨x,_,rfl⟩ := mem_image.mp hS
  have far : ¬ Near B F z (v z) := fun e => nz (mem_block.mpr
    (Relation.EqvGen.trans _ _ _ (mem_block.mp hz) (Relation.EqvGen.rel _ _ e)))
  unfold Near at far
  push Not at far
  obtain ⟨j,hj⟩ := far
  rw [abs_sub_comm] at hj
  have sq := pow_le_pow_left₀ (by positivity) hj.le 2
  rw [div_pow,one_pow,← pow_mul,show 500*2 = 1000 from rfl,sq_abs] at sq
  rw [← div_le_iff₀' (by positivity)]
  apply sq.trans
  apply le_trans _ (single_le_sum (f:=fun i => ∑ j, (F (v i) j - F i j)^2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) hz)
  exact single_le_sum (f:=fun l => (F (v z) l - F z l)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

set_option maxRecDepth 4096 in
theorem marked_area (bp : 1000 ≤ B) (nn : ∀ i j, 0 ≤ F i j)
    (col : ∀ j, ∑ i, F i j = 1) (v : Equiv.Perm I) :
    ((area (marked (family B F) v)).card:ℝ) ≤
      2*B^200*(B^1000 * ∑ i, ∑ j, (F (v i) j - F i j)^2) := by
  let C := marked (family B F) v
  have b : 0 < B := by linarith
  have pair : (C : Set (Finset I)).PairwiseDisjoint id :=
    Set.Pairwise.mono (coe_subset.mpr (filter_subset _ _)) (family_disjoint B F)
  have total := sum_le_sum (s:=C) (fun S h => exit_cost b h)
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at total
  have mass : (C.card:ℝ) ≤ B^1000 * ∑ i, ∑ j, (F (v i) j - F i j)^2 := by
    apply total.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (sum_biUnion (f:=fun i => ∑ j, (F (v i) j - F i j)^2) pair).symm.le
    exact sum_le_univ_sum_of_nonneg (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [area,card_biUnion pair,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ 2*B^200))
  have est := sum_le_sum (s:=C) (fun S h => family_bound bp nn col (mem_filter.mp h).1)
  rw [sum_const,nsmul_eq_mul,mul_comm] at est
  exact est

end Clusters
end BabaiDiameter.LogLog.Packing
