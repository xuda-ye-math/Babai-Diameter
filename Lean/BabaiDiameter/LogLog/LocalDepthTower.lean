import BabaiDiameter.LogLog.LocalDepthCard

/-! A bound on the order of a section, using generators in the derived
series of the ambient group and an exponent bound only in the section. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.LocalDepth
open Subgroup
open scoped commutatorElement

structure Tower (G : Type*) [Group G] (j L : ℕ) : Prop where
  stop : Subgroup.derivedSeries G j = ⊥
  few : ∀ i < j, Few (Subgroup.derivedSeries G i) L

namespace Tower
universe u v w
variable {G : Type u} [Group G] [Finite G] {j L : ℕ}
  (t : Tower G j L)

include t

omit [Finite G] in
private theorem abelian {i : ℕ} (hi : i < j) :
    Few (⊤ : Subgroup (Group.Abelianization (Subgroup.derivedSeries G i))) L := by
  have h := (t.few i hi).inside.map Group.Abelianization.of
  rwa [Subgroup.map_top_of_surjective _ (Group.Abelianization.surjective_of _)] at h

private theorem estimate {e : ℕ} (he : 0 < e) (k : ℕ) :
    ∀ (i : ℕ), i+k = j → ∀ {T : Type v} [Group T] [Finite T] {D : Type w} [Group D]
      (inc : T →* G), Function.Injective inc → (∀ x, inc x ∈ Subgroup.derivedSeries G i) →
      ∀ f : T →* D, Function.Surjective f → (∀ x : D, x^e = 1) → Nat.card D ≤ e ^ (L*k) := by
  induction k with
  | zero =>
    intro i hi T gt ft D gd inc inj sub f onto _
    rw [Nat.mul_zero,pow_zero]
    apply le_of_eq
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨1,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := onto y
    have hx := sub x
    rw [Nat.add_zero] at hi
    rw [hi,t.stop,mem_bot,← map_one inc] at hx
    rw [inj hx,map_one]
  | succ k ih =>
    intro i hi T gt ft D gd inc inj sub f onto killed
    let B := Subgroup.derivedSeries G i
    let β := inc.codRestrict B sub
    let α := Group.Abelianization.of.comp β
    let N := α.ker.map f
    have : N.Normal := (inferInstance : α.ker.Normal).map f onto
    have : Finite (Group.Abelianization (Subgroup.derivedSeries G i)) :=
      Finite.of_surjective _ (Group.Abelianization.surjective_of _)
    have high : Nat.card (D ⧸ N) ≤ e ^ L := by
      apply abelian_image (t.abelian (i:=i) (by omega)) he α ((QuotientGroup.mk' N).comp f)
        ((QuotientGroup.mk'_surjective N).comp onto)
      · intro x hx
        rw [MonoidHom.mem_ker,MonoidHom.comp_apply,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
        exact ⟨x,hx,rfl⟩
      · intro y
        obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective N y
        rw [← map_pow,killed,map_one]
    have pos (x : α.ker) : inc x.val ∈ Subgroup.derivedSeries G (i+1) := by
      have hx : β x.val ∈ Group.Abelianization.of.ker := MonoidHom.mem_ker.mpr
        (MonoidHom.mem_ker.mp x.property)
      rw [Group.Abelianization.ker_of] at hx
      have u : inc x.val ∈ (_root_.commutator B).map B.subtype := ⟨_,hx,rfl⟩
      rw [← Subgroup.derivedSeries_one,Layers.inside,Layers.succ,Layers.zero] at u
      exact u
    have low : Nat.card N ≤ e ^ (L*k) :=
      ih (i+1) (by omega) (inc.comp α.ker.subtype) (inj.comp α.ker.subtype_injective) pos
        (f.subgroupMap α.ker) (f.subgroupMap_surjective α.ker)
        (fun x => Subtype.ext (killed x.val))
    rw [N.card_eq_card_quotient_mul_card_subgroup,Nat.mul_succ,add_comm,pow_add]
    exact Nat.mul_le_mul high low

theorem card {T : Type v} [Group T] [Finite T] {D : Type w} [Group D] {e : ℕ} (he : 0 < e)
    (inc : T →* G) (inj : Function.Injective inc) (f : T →* D) (onto : Function.Surjective f)
    (killed : ∀ x : D, x^e = 1) : Nat.card D ≤ e ^ (L*j) :=
  t.estimate he j 0 (zero_add _) inc inj (by simp) f onto killed

theorem section_card {A : Type v} [Group A] (q : G →* A) (onto : Function.Surjective q)
    (D : Subgroup A) {e : ℕ} (he : 0 < e) (killed : ∀ x : D, x^e = 1) :
    Nat.card D ≤ e ^ (L*j) := by
  let T := D.comap q
  let f := (q.comp T.subtype).codRestrict D (fun x => x.property)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := onto y.val
    exact ⟨⟨x,show q x ∈ D from hx.symm ▸ y.property⟩,Subtype.ext hx⟩
  exact t.card he T.subtype T.subtype_injective f surj killed

end Tower
end BabaiDiameter.LogLog.LocalDepth
