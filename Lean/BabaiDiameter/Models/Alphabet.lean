import BabaiDiameter.Foundations.Balls

/-! Generating and covering alphabets. The same doubling construction is applied
independently to the small generating set and the whole window. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Vtlean.NonVN Finset
open scoped Pointwise
universe u
variable {G : Type u} [Group G] {A B S : Finset G} {X r : ℝ}

/-- Adding an element outside the doubled ball at least doubles its volume. -/
theorem doubling_step (hr : 0 ≤ r) (sub : A ⊆ B) {x : G}
    (hx : x ∈ B) (far : x ∉ ball A (r+r)) : 2 * (ball A r).card ≤ (ball B (r+1)).card := by
  classical
  let C := ball A r
  let D := C.image (fun y => y*x)
  have sep : Disjoint C D := by
    refine disjoint_left.mpr ?_
    intro z hz hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    exact far (by simpa using mem_ball_mul hr hr (mem_ball_inv hy) hz)
  have eq : D.card = C.card := card_image_of_injective _ (fun _ _ h => mul_right_cancel h)
  have inc : C ∪ D ⊆ ball B (r+1) := by
    intro g hg
    rcases mem_union.mp hg with hc | hd
    · exact ball_mono (by linarith : r ≤ r+1) (ball_mono_set sub hc)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    exact mem_ball_mul hr zero_le_one (ball_mono_set sub hy) (subset_ball le_rfl hx)
  have le := card_le_card inc
  rw [card_union_of_disjoint sep, eq, ← two_mul] at le
  exact le

/-- No generation or symmetry hypothesis is needed for the small covering set. -/
theorem sparse_cover [Finite G] (size : log (Nat.card G) ≤ X) (T : Finset G) :
    ∃ A : Finset G, A ⊆ T ∧ (A.card : ℝ) ≤ 2 * X ∧ T ⊆ ball A (4 * X) := by
  classical
  let _ := Fintype.ofFinite G
  let P := fun n : ℕ => ∃ A : Finset G, A ⊆ T ∧ A.card ≤ n ∧ 2^n ≤ (ball A n).card
  let n := Nat.findGreatest P (Nat.card G)
  have init : P 0 :=
    ⟨∅, empty_subset T, le_rfl, by rw [pow_zero]; exact card_pos.mpr ⟨1, one_ball _ _⟩⟩
  obtain ⟨A, sub, small, large⟩ := (Nat.findGreatest_spec (Nat.zero_le (Nat.card G)) init : P n)
  have cap : 2^n ≤ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact large.trans (card_le_univ _)
  have len : (n : ℝ) ≤ 2 * X := by
    have upper : (2:ℝ)^n ≤ (Nat.card G : ℝ) := by exact_mod_cast cap
    have hi := (log_le_log (by positivity) upper).trans size
    rw [log_pow] at hi
    linarith [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨A,sub,(Nat.cast_le.mpr small).trans len,?_⟩
  intro x hx
  apply ball_mono (by linarith : (n:ℝ)+n ≤ 4*X)
  by_contra far
  have step := doubling_step (Nat.cast_nonneg (α := ℝ) n) (subset_insert x A) (mem_insert_self _ _) far
  have more : P (n+1) := by
    refine ⟨insert x A, insert_subset hx sub, (card_insert_le _ _).trans (Nat.succ_le_succ small),?_⟩
    rw [pow_succ', Nat.cast_succ]
    exact (Nat.mul_le_mul_left 2 large).trans step
  have bound : n+1 ≤ Nat.card G := Nat.lt_two_pow_self.trans_le cap
  exact (Nat.lt_irrefl n) (Nat.le_findGreatest bound more)

theorem closure_of_cover (hr : 0 ≤ r) (cover : S ⊆ ball A r)
    (gen : Subgroup.closure (S : Set G) = ⊤) : Subgroup.closure (A : Set G) = ⊤ := by
  apply top_unique
  rw [← gen]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  obtain ⟨w,letters,_,rfl⟩ := (mem_ball_iff hr).mp (cover hx)
  apply Subgroup.list_prod_mem
  intro y hy
  rcases letters y hy with ha | ha
  · exact Subgroup.subset_closure ha
  · exact inv_inv y ▸ (Subgroup.closure (A : Set G)).inv_mem (Subgroup.subset_closure ha)

theorem alphabet_card (A : Finset G) : (alphabet A).card ≤ 1 + 2*A.card := by
  classical
  rw [alphabet]
  have le := card_union_le A A⁻¹
  rw [card_inv] at le
  exact (card_insert_le _ _).trans (by omega)

theorem alphabet_subset (unit : 1 ∈ B) (inv : ∀ b ∈ B, b⁻¹ ∈ B) (sub : A ⊆ B) :
    alphabet A ⊆ B := by
  intro x hx
  rcases mem_alphabet.mp hx with rfl | h | h
  · exact unit
  · exact sub h
  · exact inv_inv x ▸ inv _ (sub h)

structure Auxiliary (V : BallSystem G) (S : Finset G) (R X : ℝ) (A : Finset G) : Prop where
  sub : A ⊆ V.sets R
  admissible : Admissible A
  core : ∃ B : Finset G, B ⊆ S ∧ B ⊆ A ∧ Admissible B
  small : (A.card : ℝ) ≤ 20 * X
  covers : V.sets R ⊆ ball A (⌈4 * X⌉₊ : ℝ)

theorem auxiliary_exists [Finite G] (V : BallSystem G) (size : log (Nat.card G) ≤ X)
    (xp : 1 ≤ X) (adm : Admissible S) (steps : S ⊆ V.sets 1) {R : ℝ} (rp : 1 ≤ R) :
    ∃ A : Finset G, Auxiliary V S R X A := by
  classical
  obtain ⟨B,bs,bn,bc⟩ := sparse_cover size S
  obtain ⟨C,cs,cn,cc⟩ := sparse_cover size (V.sets R)
  have gen := closure_of_cover (by linarith : 0 ≤ 4*X) bc adm.generates
  have sub : (B ∪ C) ⊆ V.sets R := union_subset (bs.trans (steps.trans (V.mono rp))) cs
  have ad (T : Finset G) (inc : B ⊆ T) : Admissible (alphabet T) := by
    refine ⟨one_alphabet _, fun _ ht => inv_alphabet.mpr ht, top_unique ?_⟩
    rw [← gen]
    exact Subgroup.closure_mono (Finset.coe_subset.mpr (fun _ h => letters (inc h)))
  refine ⟨alphabet (B ∪ C), alphabet_subset (V.one (by linarith)) (fun _ => V.inv) sub,
    ad _ subset_union_left, ⟨alphabet B, alphabet_subset adm.unit adm.inv bs,
      alphabet_mono subset_union_left, ad B (Subset.refl _)⟩, ?_, ?_⟩
  · have upper : ((alphabet (B ∪ C)).card : ℝ) ≤ 1 + 2 * ((B.card : ℝ) + C.card) := by
      exact_mod_cast (alphabet_card (B ∪ C)).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (card_union_le _ _)) _)
    linarith
  · exact cc.trans ((ball_mono_set (show C ⊆ alphabet (B ∪ C) from
      fun _ h => letters (mem_union_right _ h))).trans (ball_mono (Nat.le_ceil _)))

end BabaiDiameter
