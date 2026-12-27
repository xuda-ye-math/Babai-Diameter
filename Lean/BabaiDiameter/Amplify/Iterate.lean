import BabaiDiameter.Amplify.Increase

/-! Iteration stops at the first crossing of the prescribed rank, with a controlled overshoot. -/
set_option autoImplicit false
namespace BabaiDiameter.Amplify
open Module Submodule Vtlean.NonVN Natural Mixing
variable {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H} {p : H →* G}
  {B : BallSystem G} {t r d : ℝ} {y : H}

theorem iterate (s : Spread ρ μ) (big : 10 ≤ (finrank K V:ℝ))
    (short : Short p B t μ) (ht : 0 ≤ t) (hr : 0 ≤ r) (hy : p y ∈ B.sets r)
    (pos : 1 ≤ weight ρ y) (small : weight ρ y ≤ d) (lo : 4*d ≤ finrank K V) (j : ℕ) :
    ∃ x : H, p x ∈ B.sets (j*(2*t+r)) ∧ weight ρ x ≤ 2*d ∧
      (d < weight ρ x ∨ (j:ℝ) ≤ weight ρ x) := by
  induction j with
  | zero =>
    refine ⟨1,?_,?_,Or.inr ?_⟩
    · rw [map_one,Nat.cast_zero,zero_mul]
      exact B.one le_rfl
    · rw [trivial]
      linarith
    · rw [trivial,Nat.cast_zero]
  | succ j ih =>
    obtain ⟨x,hx,upper,stop⟩ := ih
    rw [Nat.cast_succ,add_mul,one_mul]
    rcases stop with h | h
    · exact ⟨x,B.mono (le_add_of_nonneg_right (by positivity)) hx,upper,Or.inl h⟩
    by_cases done : d < weight ρ x
    · exact ⟨x,B.mono (le_add_of_nonneg_right (by positivity)) hx,upper,Or.inl done⟩
    obtain ⟨g,hg,up⟩ := increase s big (x:=x) (by linarith) pos
    refine ⟨x*(g*y*g⁻¹),?_,?_,Or.inr (le_trans (by linarith only [h]) up)⟩
    · rw [map_mul,map_mul,map_mul,map_inv]
      exact B.mul (by positivity) (by positivity) hx (B.conjugate ht hr (short _ hg) hy)
    · apply (weight_mul _ _ _).trans
      rw [weight_conj]
      linarith only [small,done]

theorem amplify (s : Spread ρ μ) (big : 10 ≤ (finrank K V:ℝ))
    (short : Short p B t μ) (ht : 0 ≤ t) (hr : 0 ≤ r) (hy : p y ∈ B.sets r)
    (pos : 1 ≤ weight ρ y) (small : weight ρ y ≤ d) (lo : 4*d ≤ finrank K V) :
    ∃ x : H, p x ∈ B.sets (finrank K V*(2*t+r)) ∧ d < weight ρ x ∧ weight ρ x ≤ 2*d := by
  obtain ⟨x,hx,upper,h⟩ := iterate s big short ht hr hy pos small lo (finrank K V)
  exact ⟨x,hx,h.resolve_right (by linarith),upper⟩


end BabaiDiameter.Amplify
