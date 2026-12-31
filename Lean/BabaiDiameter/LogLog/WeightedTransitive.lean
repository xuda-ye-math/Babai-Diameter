import BabaiDiameter.LogLog.WeightedPrimitive

/-! A quadratic logarithmic budget for the total weight on a transitive orbit.
The two smaller indices in a block decomposition have product at most the
original index, so their squared logarithms fit in the same budget. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Sharing Sections Subgroup
open scoped commutatorElement

variable {ι : Type} [Finite ι] {T : ι → Type} [∀ i, Group (T i)]
  [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]

namespace Weighted
variable {G : Type} [Group G] {δ : G →* (∀ i, T i)} [δ.range.Normal]
  {A : Subgroup G}

theorem split_live (na : ∀ i, ¬ IsMulCommutative (T i))
    {m : ℕ} (endAt : Layers.term δ.ker m = ⊥) (A D : Subgroup G) [D.Normal] :
    weightSum T (live δ A.normalCore) ≤ weightSum T (live δ D) +
      weightSum T (live (δ.comp D.subtype) (A.subgroupOf D).normalCore) := by
  have t := core_image na endAt A D _ (A.subgroupOf D).normalCore_le
  apply weightSum_union_le
  intro i hi
  by_cases h : i ∈ support (D.map δ)
  · right
    refine ⟨by rw [live_id]; exact h,?_⟩
    rintro ⟨x,hx,n⟩
    exact hi.2 ⟨x,t hx,n⟩
  exact .inl ⟨hi.1,h⟩

theorem primitive [Finite G] {C : ℝ} (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (reduced : ∀ i, ¬ IsAlternatingCopy (T i) ∨ Nat.card (T i) ≤ 60)
    {m : ℕ} (endAt : Layers.term δ.ker m = ⊥)
    (nt : A ≠ ⊤) (max : ∀ D : Subgroup G, A < D → D = ⊤) :
    weightSum T (live δ A.normalCore) ≤ 100*C*log A.index^2 := by
  have lo := Primitive.two_index nt
  have cp : log A.index ^ 2 ≤ C * log A.index ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ch
  by_cases inside : δ.ker ≤ A
  · rcases (live δ A.normalCore).eq_empty_or_nonempty with e|⟨i,hi⟩
    · rw [e,weightSum_empty]
      positivity
    have gen := max (A ⊔ (factor T i).comap δ) (lt_of_le_not_ge le_sup_left
      (fun le => factor_out na hi (le_sup_right.trans le)))
    have one := single degree ch (na i) (reduced i) lo (visible_degree na inside hi)
    have rest := complement na inside gen
    have sub : live δ A.normalCore ⊆ (live δ A.normalCore \ {i}) ∪ {i} := by
      intro j hj
      exact or_iff_not_imp_right.mpr fun ne => ⟨hj,ne⟩
    apply (weightSum_union_le T sub).trans
    rw [weightSum_singleton]
    linarith only [one,rest,linear lo,cp,sq_nonneg (log A.index)]
  · by_contra no
    apply inside
    apply Layers.backward (endAt.le.trans bot_le)
    intro j _ h
    by_contra m
    have gen := max (A ⊔ Layers.term δ.ker j)
      (lt_of_le_not_ge le_sup_left (fun a => m (le_sup_right.trans a)))
    apply no
    apply (abelian (δ:=δ) na nt gen h).trans
    linarith only [cp,sq_nonneg (log A.index)]

end Weighted

theorem weighted_transitive {C : ℝ} (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (reduced : ∀ i, ¬ IsAlternatingCopy (T i) ∨ Nat.card (T i) ≤ 60)
    {m : ℕ} {F : Type} [Group F] [Finite F] {p : F →* (∀ i, T i)} [p.range.Normal]
    (endAt : Layers.term p.ker m = ⊥) (A : Subgroup F) :
    weightSum T (live p A.normalCore) ≤ 100*C*log A.index^2 := by
  suffices h : ∀ n : ℕ, ∀ {F : Type} [Group F] [Finite F] {p : F →* (∀ i, T i)}
      [p.range.Normal], Layers.term p.ker m = ⊥ → ∀ A : Subgroup F, A.index ≤ n →
      weightSum T (live p A.normalCore) ≤ 100*C*log A.index^2 from h _ endAt A le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F _ _ p _ endAt A le
    by_cases top : A = ⊤
    · rw [top,show (⊤ : Subgroup F).normalCore = ⊤ from top_unique
        (normal_le_normalCore.mpr le_rfl),live_top,weightSum_empty]
      positivity
    by_cases max : ∀ D : Subgroup F, A < D → D = ⊤
    · exact Weighted.primitive degree ch na reduced endAt top max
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
    refine (Weighted.split_live na endAt A D.normalCore).trans ((add_le_add first second).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (index_budget lt) (zero_le_one.trans ch)]

end BabaiDiameter.LogLog
