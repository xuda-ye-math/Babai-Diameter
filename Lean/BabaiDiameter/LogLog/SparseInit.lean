import BabaiDiameter.LogLog.SparseEnlarge

/-! Unless a sparse list already leaves the class, short conjugates give
independent binary products. Two products collide in each reduced quotient. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace Sparse
variable {s : Scales} {G : Type} [Group G]
  {V : BallSystem G} {A : Finset G} {m : ℕ}

variable {z : G} {F T : Finset G} {i : ℕ}

def AllSmall (s : Scales) (A : Finset G) (z : G) : Prop :=
  ∀ F : Finset G, F ⊆ ball A (s.W^5/10) → (F.card:ℝ) ≤ s.W^5 → Small s.B (span z F)

namespace Setup

variable (h : Setup s V A m)
include h

theorem fresh (nz : z ≠ 1) (sz : z ∈ V.sets ((s.P:ℝ)^10)) (small : AllSmall s A z)
    (hi : i ≤ rounds s) (sub : F ⊆ ball A (i:ℝ)) (num : F.card ≤ i) :
    ∃ g ∈ ball A ((i+1:ℕ):ℝ), g*z*g⁻¹ ∉ span z F := by
  by_contra! no
  have inc : stage A {z} (i+1) ≤ span z F := by
    rw [← span_ball]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,hg,rfl⟩
    exact no _ hg
  have rev : span z F ≤ stage A {z} i := by
    rw [← span_ball]
    exact span_mono _ sub
  have eq := stage_stable h.gen.gen (inc.trans rev)
  have closed : span z F = normalClosure ({z}:Set G) :=
    le_antisymm (rev.trans stage_le_normalClosure)
      ((eq.ge.trans (stage_mono (Nat.le_succ i))).trans inc)
  have len := (Nat.cast_le (α:=ℝ) |>.mpr (hi.trans (rounds_fit s))).trans (radius_fit s)
  have short := sub.trans (ball_mono len)
  have count := (Nat.cast_le (α:=ℝ) |>.mpr num).trans
    (len.trans (div_le_self (pow_nonneg s.Wp.le _) (by norm_num)))
  have normal : (span z F).Normal := closed.symm ▸ inferInstanceAs
    (normalClosure ({z}:Set G)).Normal
  have bot := h.ex _ normal (.inl ⟨small F short count,
    (h.controlled sz short).mono (pow_le_pow_right₀ s.P1 (by decide))⟩)
  exact nz (Subgroup.mem_bot.mp (bot.le (closed.ge (subset_normalClosure (Set.mem_singleton _)))))

theorem initial (nz : z ≠ 1) (sz : z ∈ V.sets ((s.P:ℝ)^10)) (small : AllSmall s A z)
    (i : ℕ) (hi : i ≤ rounds s) :
    ∃ F : Finset G, F ⊆ ball A (i:ℝ) ∧ F.card ≤ i ∧
      ∃ T : Finset G, 2^i ≤ T.card ∧ T ⊆ V.sets (i*(s.P:ℝ)^11) ∧ (T:Set G) ⊆ span z F := by
  induction i with
  | zero =>
    refine ⟨∅,Finset.empty_subset _,by simp,{1},by simp,?_,?_⟩
    · exact Finset.singleton_subset_iff.mpr (V.one (by positivity))
    rw [Finset.coe_singleton,Set.singleton_subset_iff]
    exact (span z ∅).one_mem
  | succ i ih =>
    have ip := Nat.le_of_succ_le hi
    obtain ⟨F,sub,num,T,big,short,inc⟩ := ih ip
    obtain ⟨g,hg,bad⟩ := h.fresh nz sz small ip sub num
    let x := g*z*g⁻¹
    let B := T.image (fun y => x*y)
    have eq : B.card = T.card :=
      Finset.card_image_of_injective _ (fun _ _ hh => mul_left_cancel hh)
    have dj : Disjoint T B := by
      apply Finset.disjoint_left.mpr
      intro u hu hb
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
      apply bad
      have a := (span z F).mul_mem (inc hu) ((span z F).inv_mem (inc hv))
      rwa [mul_inv_cancel_right] at a
    refine ⟨insert g F,Finset.insert_subset hg (sub.trans (ball_mono
      (Nat.cast_le.mpr (Nat.le_succ i)))),(Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right num 1),T ∪ B,?_,?_,?_⟩
    · rw [Finset.card_union_of_disjoint dj,eq,← two_mul,pow_succ']
      exact Nat.mul_le_mul_left _ big
    · rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      have len := (Nat.cast_le (α:=ℝ) |>.mpr (hi.trans (rounds_fit s))).trans (radius_fit s)
      have sx : x ∈ V.sets ((s.P:ℝ)^11) := h.short_letter sz (ball_mono len hg)
      apply Finset.union_subset (short.trans (V.mono (le_add_of_nonneg_left (by positivity))))
      intro y hy
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      exact V.mul (by positivity) (by positivity) sx (short hv)
    intro u hu
    have le := span_mono z (Finset.subset_insert g F)
    rcases Finset.mem_union.mp hu with t|b
    · exact le (inc t)
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp b
    exact Subgroup.mul_mem _ (generator z (Finset.mem_insert_self g F)) (le (inc hv))

end Setup

theorem collide [Finite G] (big : 2^rounds s ≤ T.card)
    (short : T ⊆ V.sets (rounds s*(s.P:ℝ)^11)) (init : (T:Set G) ⊆ stage A {z} (radius s))
    {J : Subgroup G} (mem : (T:Set G) ⊆ J) {R : Subgroup J} [R.Normal]
    (size : log (Nat.card (J ⧸ R)) ≤ s.ℓ^10*s.W^2) :
    ∃ w ∈ R.map J.subtype, w ∈ stage A {z} (radius s) ∧ w ≠ 1 ∧ w ∈ V.sets ((s.P:ℝ)^12) := by
  let : Fintype (J ⧸ R) := Fintype.ofFinite _
  let p : T → J := fun x => ⟨x.val,mem x.property⟩
  have lt : Fintype.card (J ⧸ R) < Fintype.card T := by
    rw [← Nat.card_eq_fintype_card,Fintype.card_coe]
    exact (rounds_gt s size).trans_le big
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x => (QuotientGroup.mk' R) (p x)) lt
  have depth : (p x)⁻¹*p y ∈ R := QuotientGroup.eq.mp eq
  refine ⟨x.val⁻¹*y.val,⟨_,depth,rfl⟩,?_,mt inv_mul_eq_one.mp (fun e => ne (Subtype.ext e)),?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (init x.property)) (init y.property)
  exact V.mono (initial_cost s) (V.diff (by positivity) (by positivity)
    (short x.property) (short y.property))

end Sparse
end BabaiDiameter.LogLog
