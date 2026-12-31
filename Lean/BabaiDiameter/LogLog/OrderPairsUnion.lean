import BabaiDiameter.LogLog.OrderPairsList

/-! A uniform union bound for the four entries at each index. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Screen Real
open scoped Classical

variable {G : Type} [Group G]

theorem four {Λ : Type} (μ : Law Λ) {E : Λ → Prop} {t : ℕ} {b : ℝ}
    (A B C D : ℕ → Λ → Prop)
    (cover : ∀ a, E a → ∃ i < t, (A i a ∨ B i a) ∨ (C i a ∨ D i a))
    (a : ∀ i < t, μ.pr (A i) ≤ b) (c : ∀ i < t, μ.pr (B i) ≤ b)
    (d : ∀ i < t, μ.pr (C i) ≤ b) (e : ∀ i < t, μ.pr (D i) ≤ b) :
    μ.pr E ≤ 4*t*b := by
  let Q (i : Fin t) (u : Λ) := (A i u ∨ B i u) ∨ (C i u ∨ D i u)
  have sub : μ.pr E ≤ μ.pr (fun u => ∃ i, Q i u) := by
    apply μ.pr_mono
    intro u hu
    obtain ⟨i,hi,h⟩ := cover u hu
    exact ⟨⟨i,hi⟩,h⟩
  have bd (i : Fin t) : μ.pr (Q i) ≤ b+b+(b+b) :=
    (μ.pr_or_le _ _).trans (add_le_add
      ((μ.pr_or_le _ _).trans (add_le_add (a _ i.isLt) (c _ i.isLt)))
      ((μ.pr_or_le _ _).trans (add_le_add (d _ i.isLt) (e _ i.isLt))))
  apply (sub.trans (μ.pr_exists_le_card_mul_const bd)).trans
  rw [Fintype.card_fin]
  exact le_of_eq (by ring)

theorem union_bound {Λ : Type} (μ : Law Λ) (X H : Λ → G) {t : ℕ} {P : G → Prop} {b : ℝ}
    (f : ∀ z, P z → μ.pr (fun i => Listed t (X i) (H i) z) ≤ b)
    (bn : 0 ≤ b) (x h : G) :
    μ.pr (fun i => ∃ z, Listed t x h z ∧ P z ∧ Listed t (X i) (H i) z) ≤ 4*t*b := by
  let Q (z : G) (i : Λ) := P z ∧ Listed t (X i) (H i) z
  have bd (z : G) : μ.pr (Q z) ≤ b := by
    by_cases p : P z
    · exact (μ.pr_mono fun _ h => h.2).trans (f z p)
    · exact (μ.pr_eq_zero (E:=Q z) (fun _ h => p h.1)).trans_le bn
  refine four μ (fun i => Q (x^i)) (fun i => Q (h*x^i*h⁻¹))
    (fun i => Q (h*x^i)) (fun i => Q (x^(i+1)*h⁻¹)) ?_
    (fun _ _ => bd _) (fun _ _ => bd _) (fun _ _ => bd _) (fun _ _ => bd _)
  rintro u ⟨z,(⟨i,_,hi,rfl | rfl⟩ | ⟨i,hi,rfl | rfl⟩),hz,h⟩
  · exact ⟨i,hi,.inl (.inl ⟨hz,h⟩)⟩
  · exact ⟨i,hi,.inl (.inr ⟨hz,h⟩)⟩
  · exact ⟨i,hi,.inr (.inl ⟨hz,h⟩)⟩
  · exact ⟨i,hi,.inr (.inr ⟨hz,h⟩)⟩

end BabaiDiameter.LogLog.Orders
