import BabaiDiameter.LogLog.PackingColumnsAction
import BabaiDiameter.LogLog.PackingColumnsRecords

/-! Apply the short relation bound to the subgroup preserving the selected blocks. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

namespace Clusters
open Finset
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Nonempty I]
  {B : ℝ} {C : Finset (Finset I)}

theorem decrease_div {D : ℝ} {k a c : ℕ} (b : 1 ≤ B) (d : 0 ≤ D) (ex : a*c ≤ k) :
    D/B^k ≤ D/(B^a)^c := by
  rw [← pow_mul]
  exact div_le_div_of_nonneg_left d (pow_pos (zero_lt_one.trans_le b) _) (pow_le_pow_right₀ b ex)

set_option maxRecDepth 4096 in
theorem restricted_count (orbit : SmallBlocks.OrbitBound) (walk : SmallBlocks.WalkBound)
    (p : G →* Equiv.Perm I) (A : Finset G) (bp : 10^30 ≤ B)
    {t : ℕ} (dep : (2:ℝ)^t ≤ B)
    (rel : ∀ g ∈ ball A (B^2000001), g ∈ Layers.term (⊤ : Subgroup G) t →
      ((univ.filter fun i => p g i ≠ i).card:ℝ) ≤ (Fintype.card I:ℝ)/B^2000001)
    (pair : (C : Set (Finset I)).PairwiseDisjoint id)
    (pos : ∀ S ∈ C, S.Nonempty) (cap : ∀ S ∈ C, (S.card:ℝ) ≤ 2*B^200)
    (U : Finset (preserving p C)) (ne : U.Nonempty)
    (short : ∀ u ∈ U, u.val ∈ ball A 2) :
    log ((U.image (fun u S => action p S u)).card:ℝ) ≤
      10^22*((area C).card:ℝ)+(Fintype.card I:ℝ)/B^20 := by
  have b : 1 ≤ B := by linarith
  have bp' : 0 < B := by linarith
  have raised : B ≤ B^2000 := le_self_pow₀ b (by decide)
  have dim : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have small (S : C) : (S.val.card:ℝ) ≤ (B^2000)^3 := by
    rw [← pow_mul]
    apply (cap _ S.property).trans
    apply le_trans _ (pow_le_pow_right₀ b (by decide : 201 ≤ 2000*3))
    rw [pow_succ' B 200]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have sum : (∑ S : C, (S.val.card:ℝ)) ≤ Fintype.card I :=
    (area_size pair).le.trans (Nat.cast_le.mpr (card_le_univ _))
  have len : 2*(B^2000)^500 ≤ B^2000001 := by
    rw [← pow_mul]
    apply le_trans _ (pow_le_pow_right₀ b (by decide : 1000001 ≤ 2000001))
    rw [pow_succ' B 1000000]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have aux (g : preserving p C) (hg : g ∈ ball U ((B^2000)^500))
      (gt : g ∈ Layers.term (⊤ : Subgroup (preserving p C)) t) :
      ((univ.filter fun S : C => action p S g ≠ 1).card:ℝ) ≤
        (Fintype.card I:ℝ)/(B^2000)^1000 := by
    have lg := Vtlean.NonVN.transport (preserving p C).subtype
      (by norm_num : (0:ℝ) ≤ 2) (by positivity) short hg
    have inc : (Layers.term (⊤ : Subgroup (preserving p C)) t).map
        (preserving p C).subtype ≤ Layers.term ⊤ t := by
      rw [Layers.map]
      exact Layers.mono le_top _
    have m := rel g.val (ball_mono len lg) (inc ⟨_,gt,rfl⟩)
    apply (Nat.cast_le.mpr (moved_count p pair g)).trans
    apply m.trans
    exact decrease_div b dim.le (by decide : 2000*1000 ≤ 2000001)
  have bound := SmallBlocks.core orbit walk U ne ((show 1000 ≤ B by linarith).trans raised)
    dim (dep.trans raised) (fun S : C => S.val.card)
    (fun S => (pos _ S.property).card_pos) small sum (action p) aux
  rw [area_size pair,mul_add] at bound
  apply bound.trans
  apply add_le_add le_rfl
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left dim.le (pow_pos bp' 21)
      (pow_le_pow_right₀ b (by decide : 21 ≤ 2000))) (by norm_num))
  apply le_trans (mul_le_mul_of_nonneg_right
    (by linarith : 10^22 ≤ B) (div_nonneg dim.le (pow_pos bp' 21).le))
  exact le_of_eq (by field_simp)

set_option maxRecDepth 4096 in
theorem fixed_blocks (orbit : SmallBlocks.OrbitBound) (walk : SmallBlocks.WalkBound)
    (p : G →* Equiv.Perm I) (A : Finset G) (bp : 10^30 ≤ B)
    {t : ℕ} (dep : (2:ℝ)^t ≤ B)
    (rel : ∀ g ∈ ball A (B^2000001), g ∈ Layers.term (⊤ : Subgroup G) t →
      ((univ.filter fun i => p g i ≠ i).card:ℝ) ≤ (Fintype.card I:ℝ)/B^2000001)
    (pair : (C : Set (Finset I)).PairwiseDisjoint id)
    (pos : ∀ S ∈ C, S.Nonempty) (cap : ∀ S ∈ C, (S.card:ℝ) ≤ 2*B^200)
    (E : Finset G) (sub : E ⊆ A) (ne : E.Nonempty) (y : G) (hy : y ∈ A)
    (good : ∀ x ∈ E, ∀ S ∈ C, ∀ i ∈ S, p (x*y⁻¹) i ∈ S) :
    ∃ T : Finset G, T ⊆ E ∧ T.Nonempty ∧
      log (E.card:ℝ) ≤ log (T.card:ℝ) + (10^22*((area C).card:ℝ)+(Fintype.card I:ℝ)/B^20) ∧
      ∀ x ∈ T, ∀ z ∈ T, ∀ i ∈ area C, p (x*y⁻¹) i = p (z*y⁻¹) i := by
  let lift (x : G) : preserving p C :=
    if h : x*y⁻¹ ∈ preserving p C then ⟨x*y⁻¹,h⟩ else 1
  have val (x : G) (hx : x ∈ E) : (lift x).val = x*y⁻¹ := by
    have h : x*y⁻¹ ∈ preserving p C := mem_preserving (good x hx)
    simp [lift,h]
  have short (u : preserving p C) (hu : u ∈ E.image lift) : u.val ∈ ball A 2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    rw [val x hx,show (2:ℝ) = 1+1 by norm_num]
    exact mem_ball_mul zero_le_one zero_le_one (subset_ball le_rfl (sub hx))
      (mem_ball_inv (subset_ball le_rfl hy))
  have count := restricted_count orbit walk p A bp dep rel pair pos cap
    _ (ne.image lift) short
  rw [image_image] at count
  obtain ⟨T,te,tn,cost,eq⟩ := fiber E ne
    ((fun (u : preserving p C) S => action p S u) ∘ lift)
  refine ⟨T,te,tn,cost.trans (add_le_add le_rfl count),?_⟩
  intro x hx z hz i hi
  obtain ⟨S,hS,m⟩ := mem_biUnion.mp hi
  have same : action p (⟨S,hS⟩ : C) (lift x) = action p (⟨S,hS⟩ : C) (lift z) :=
    congrFun (eq x hx z hz) ⟨S,hS⟩
  rw [← val x (te hx),← val z (te hz)]
  exact action_eq.mp same i m

end Clusters
end BabaiDiameter.LogLog.Packing
