import BabaiDiameter.LogLog.RecordsData

/-! Differences in one quotient fiber belong to a soluble subgroup.
A quotient smaller than the table forces a nontrivial difference. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Records
open Real Vtlean.NonVN
open scoped Classical

variable {G Y : Type} [Group G] {A T V D S : Finset G} {s : Scales} {f : Frame s}
  {m : ℕ} {σ : ℝ}

theorem fibers [Finite G] {J : Subgroup G} (eq : J = Subgroup.closure (T:Set G))
    (R : Subgroup J) [R.Normal] [Group.IsSolvable R] :
    ∃ (q : G → (J ⧸ R)) (S : Finset G), (S:Set G) = Frozen.diff T q ∧
      Group.IsSolvable (Subgroup.closure (S:Set G)) := by
  let q (x : G) : J ⧸ R := if hx : x ∈ J then (⟨x,hx⟩ : J) else 1
  obtain ⟨S,hS⟩ := (Frozen.diff T q).toFinite.exists_finset_coe
  refine ⟨q,S,hS,?_⟩
  have sub : Subgroup.closure (S:Set G) ≤ R.map J.subtype := by
    apply (Subgroup.closure_le _).mpr
    rw [hS]
    rintro _ ⟨u,hu,v,hv,e,rfl⟩
    have a : u ∈ J := eq.ge (Subgroup.subset_closure hu)
    have b : v ∈ J := eq.ge (Subgroup.subset_closure hv)
    dsimp only [q] at e
    rw [dite_eq_left a,dite_eq_left b] at e
    exact ⟨(⟨u,a⟩ : J)⁻¹ * (⟨v,b⟩ : J),QuotientGroup.eq.mp e,rfl⟩
  have sol : Group.IsSolvable (R.map J.subtype) :=
    Group.isSolvable_of_surjective (J.subtype.subgroupMap_surjective R)
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective sub)

theorem collision [Finite Y] {q : G → Y} (eq : (S:Set G) = Frozen.diff T q)
    (pos : 0 < T.card) (more : log (Nat.card Y) < log (T.card:ℝ)) :
    ∃ x ∈ S, x ≠ 1 := by
  by_contra! no
  have inj : Function.Injective (fun x : T => q x.val) := by
    intro u v e
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    apply no
    change u.val⁻¹*v.val ∈ (S:Set G)
    rw [eq]
    exact ⟨u.val,u.property,v.val,v.property,e,rfl⟩
  have le := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at le
  exact more.not_ge (log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr le))

theorem short_fibers {q : G → Y} (eq : (S:Set G) = Frozen.diff T q)
    (inside : T ⊆ ball A (2*(m:ℝ)+6)) : S ⊆ ball A (4*(m:ℝ)+12) := by
  intro x hx
  have mem : x ∈ Frozen.diff T q := eq ▸ hx
  obtain ⟨u,hu,v,hv,_,rfl⟩ := mem
  have h : 0 ≤ 2*(m:ℝ)+6 := by positivity
  exact ball_mono (by linarith : 2*(m:ℝ)+6+(2*(m:ℝ)+6) ≤ 4*(m:ℝ)+12)
    (mem_ball_mul h h (mem_ball_inv (inside hu)) (inside hv))

end BabaiDiameter.LogLog.Records
