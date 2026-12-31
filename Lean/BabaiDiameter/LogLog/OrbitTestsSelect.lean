import BabaiDiameter.LogLog.Chains

/-! A short strict-drop chain gives an equivalent finite list of centralizer tests. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.OrbitTests
open Vtlean.NonVN Finset
variable {G : Type} [Group G] {C B E : Set G} {m : ℕ}

theorem select (sub : B ⊆ E) (short : ShortChains (C ∪ E) m) :
    ∃ T : Finset G, T.card < m ∧ (∀ t ∈ T, t ∈ B) ∧
      ∀ y ∈ C, (∀ t ∈ T, Commute y t) → ∀ t ∈ B, Commute y t := by
  classical
  by_contra no
  have grow (n : ℕ) (le : n ≤ m) :
      ∃ a b : Fin n → G, (∀ i, a i ∈ C ∧ b i ∈ B) ∧
        (∀ i, ¬ Commute (a i) (b i)) ∧ ∀ i j, i < j → Commute (a i) (b j) := by
    induction n with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨a, b, members, ne, comm⟩ := ih (by omega)
      let T := univ.image b
      have card : T.card < m :=
        lt_of_le_of_lt (card_image_le.trans (card_univ.trans (Fintype.card_fin n)).le) le
      have inside (t : G) (ht : t ∈ T) : t ∈ B := by
        obtain ⟨j, _, rfl⟩ := mem_image.mp ht
        exact (members j).2
      have bad : ¬ ∀ y ∈ C, (∀ t ∈ T, Commute y t) → ∀ t ∈ B, Commute y t :=
        fun h => no ⟨T, card, inside, h⟩
      push Not at bad
      obtain ⟨y, hy, pass, x, hx, fail⟩ := bad
      let a' : Fin (n + 1) → G := Fin.cons y a
      let b' : Fin (n + 1) → G := Fin.cons x b
      refine ⟨a', b', ?_, ?_, ?_⟩
      · exact Fin.cases ⟨hy, hx⟩ (fun i => members i)
      · exact Fin.cases fail (fun i => ne i)
      · intro i j hij
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero i hij).elim
        | succ j =>
          cases i using Fin.cases with
          | zero => exact pass _ (mem_image_of_mem b (mem_univ j))
          | succ i => exact comm i j (Fin.succ_lt_succ_iff.mp hij)
  obtain ⟨a, b, members, ne, comm⟩ := grow m le_rfl
  exact short ⟨a, b, fun i => ⟨Or.inl (members i).1, Or.inr (sub (members i).2)⟩, ne, comm⟩

theorem conj_mono {S : Finset G} {A : Set G} {i j : ℕ} (le : i ≤ j) :
    conjugates S A i ⊆ conjugates S A j := by
  rintro _ ⟨g, hg, a, ha, rfl⟩
  exact ⟨g, ball_mono (Nat.cast_le.mpr le) hg, a, ha, rfl⟩

theorem stable (S : Finset G) (A C : Set G) (short : ShortChains (C ∪ conjugates S A m) m) :
    ∃ j < m, ∀ y ∈ C, (∀ t ∈ conjugates S A j, Commute y t) →
      ∀ t ∈ conjugates S A (j + 1), Commute y t := by
  by_contra! no
  choose y hy pass x hx fail using fun i : Fin m => no i.val i.isLt
  apply short
  refine ⟨x, y, fun i => ⟨Or.inr (conj_mono i.isLt (hx i)), Or.inl (hy i)⟩,
    fun i he => fail i he.symm, ?_⟩
  intro i j lt
  exact (pass j _ (conj_mono (show i.val + 1 ≤ j.val from lt) (hx i))).symm

end BabaiDiameter.LogLog.OrbitTests
