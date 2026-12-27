import BabaiDiameter.Sharing.Orbit

/-! An elementary bound for a product quotient on any orbit, with a soluble kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}

universe u
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  (na : ∀ i, ¬ IsMulCommutative (T i))
include na

theorem transitive {n m : ℕ} {F : Type u} [Group F] [Finite F]
    {p : F →* (∀ i, T i)} [p.range.Normal] (endAt : Layers.term p.ker m = ⊥)
    (A : Subgroup F) (le : A.index ≤ n) :
    ((live p A.normalCore).ncard:ℝ) ≤ 20 * log A.index^2 := by
  induction n using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases top : A = ⊤
    · rw [top,show (⊤ : Subgroup F).normalCore = ⊤ from top_unique
        (normal_le_normalCore.mpr le_rfl),live_top,Set.ncard_empty,Nat.cast_zero]
      positivity
    by_cases max : ∀ D : Subgroup F, A < D → D = ⊤
    · exact primitive na endAt top max
    push Not at max
    obtain ⟨D,lt,nt⟩ := max
    obtain ⟨_,s,t⟩ := Primitive.split_index lt nt
    have := range_normal (δ:=p) na D.normalCore
    have v : (A.subgroupOf D.normalCore).index ≤ (A.subgroupOf D).index :=
      Subgroup.relIndex_le_of_le_right D.normalCore_le
        (Subgroup.index_pos (H:=A.subgroupOf D)).ne'
    have first := ih _ (t.trans_le le) endAt D le_rfl
    have second := ih _ (s.trans_le le) (inherited endAt D.normalCore)
      (A.subgroupOf D.normalCore) v
    have k := Nat.cast_le (α:=ℝ) |>.mpr (split_live na endAt A D.normalCore)
    rw [Nat.cast_add] at k
    exact k.trans ((add_le_add first second).trans (index_budget lt))

end BabaiDiameter.Sharing
