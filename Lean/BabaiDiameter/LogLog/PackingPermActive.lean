import BabaiDiameter.LogLog.PackingSpread
import BabaiDiameter.LogLog.PackingSmall

/-! Maximizing cardinality with a penalty for each active point. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Permutations

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] (p : G →* Equiv.Perm I)

def active (E : Finset G) : Finset I :=
  univ.filter fun i => ∃ x ∈ E, ∃ y ∈ E, p x i ≠ p y i

theorem inactive {E : Finset G} {i : I} (h : i ∉ active p E) {x y : G}
    (hx : x ∈ E) (hy : y ∈ E) : p x i = p y i := by
  by_contra ne
  exact h (mem_filter.mpr ⟨mem_univ _,x,hx,y,hy,ne⟩)

private theorem active_bound {E : Finset G} (ne : E.Nonempty)
    (inj : Set.InjOn p (E:Set G)) :
    log (E.card:ℝ) ≤ (active p E).card*log (Fintype.card I) := by
  have good : Set.InjOn (Spread.record p (active p E)) (E:Set G) := by
    intro x hx y hy same
    apply inj hx hy
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ active p E
    · exact (Spread.record_eq p _).mp same i hi
    · exact inactive p hi hx hy
  have count := card_le_univ (E.image (Spread.record p (active p E)))
  rw [card_image_of_injOn good,Fintype.card_fun,Fintype.card_coe] at count
  have bound := log_le_log (Nat.cast_pos.mpr ne.card_pos) (Nat.cast_le.mpr count)
  rwa [Nat.cast_pow,log_pow] at bound

def Prescribed (E : Finset G) (Ω : Finset I) : Prop :=
  ∀ T : Finset G, T ⊆ E → T.Nonempty → ∀ S : Finset I, S ⊆ Ω →
    (∀ x ∈ T, ∀ y ∈ T, ∀ i ∈ S, p x i = p y i) →
      log (T.card:ℝ)+10^25*(S.card:ℝ) ≤ log (E.card:ℝ)

private theorem removed {T E : Finset G} (sub : T ⊆ E)
    {S : Finset I} (inc : S ⊆ active p E)
    (fix : ∀ x ∈ T, ∀ y ∈ T, ∀ i ∈ S, p x i = p y i) :
    (active p T).card + S.card ≤ (active p E).card := by
  have dis : Disjoint (active p T) S := by
    apply disjoint_left.mpr
    intro i hi hs
    obtain ⟨x,hx,y,hy,ne⟩ := (mem_filter.mp hi).2
    exact ne (fix x hx y hy i hs)
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  apply union_subset _ inc
  intro i hi
  obtain ⟨x,hx,y,hy,ne⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,x,sub hx,y,sub hy,ne⟩

theorem select (A : Finset G) (ne : A.Nonempty) {B : ℝ} (size : log (Fintype.card I) ≤ B)
    (big : 10^26*(Fintype.card I:ℝ) < log ((A.image p).card:ℝ)) :
    ∃ E : Finset G, E ⊆ A ∧ E.Nonempty ∧ (active p E).Nonempty ∧
      (Fintype.card I:ℝ) ≤ (active p E).card*B ∧ Prescribed p E (active p E) := by
  obtain ⟨R,ra,inj,img⟩ := exists_subset_injOn_image_eq_of_surjOn (f := p)
    (A:Set G) (A.image p) (by rw [coe_image]; exact Set.surjOn_image _ _)
  have rn : R.Nonempty := Finset.Nonempty.of_image (f := p) (img.symm ▸ ne.image p)
  rw [← img,card_image_of_injOn inj] at big
  let family := R.powerset.filter Finset.Nonempty
  have mem (T : Finset G) : T ∈ family ↔ T ⊆ R ∧ T.Nonempty := by
    simp only [family,mem_filter,mem_powerset]
  have self := (mem R).mpr ⟨Subset.refl _,rn⟩
  let merit := fun T => log (T.card:ℝ)-10^25*((active p T).card:ℝ)
  obtain ⟨E,hE,best⟩ := exists_max_image family merit ⟨R,self⟩
  obtain ⟨er,en⟩ := (mem E).mp hE
  have dense : (Fintype.card I:ℝ) < log (E.card:ℝ) := by
    have e := best R self
    unfold merit at e
    have bound : ((active p R).card:ℝ) ≤ Fintype.card I := Nat.cast_le.mpr (card_le_univ _)
    linarith only [big,e,bound,Nat.cast_nonneg (α := ℝ) (Fintype.card I),
      Nat.cast_nonneg (α := ℝ) (active p E).card]
  have less := dense.trans_le ((active_bound p en (inj.mono (coe_subset.mpr er))).trans
    (mul_le_mul_of_nonneg_left size (Nat.cast_nonneg _)))
  have pos : (active p E).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul] at less
    exact less.not_ge (Nat.cast_nonneg _)
  refine ⟨E,er.trans (coe_subset.mp ra),en,pos,less.le,?_⟩
  intro T te tn S inc fix
  have e := best T ((mem T).mpr ⟨te.trans er,tn⟩)
  unfold merit at e
  have le : ((active p T).card:ℝ)+S.card ≤ (active p E).card := by
    exact_mod_cast removed p te inc fix
  linarith only [e,le]

end Permutations

end BabaiDiameter.LogLog.Packing
