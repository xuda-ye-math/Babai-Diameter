import BabaiDiameter.Averaging.Support

/-! A finite descent in the support radius, without requiring any minimizing law. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Averaging
variable {G : Type*} [Group G] {V : BallSystem G} {r a t u : ℝ} {N : ℕ}

theorem descent (f : Law G → ℝ) (rp : 0 ≤ r) (ap : 0 ≤ a)
    (start : f (Law.pure 1) ≤ u) (last : a^N*u < t)
    (floor : ∀ μ : Law G, μ.support ⊆ V.sets (r*2^N) → t ≤ f μ) :
    ∃ q : ℝ, r ≤ q ∧ q ≤ r*2^N ∧
    ∃ μ : Law G, μ.support ⊆ V.sets q ∧
      ∀ ν : Law G, ν.support ⊆ V.sets (2*q) → a*f μ ≤ f ν := by
  by_contra! bad
  have reach : ∀ n ≤ N, ∃ μ : Law G, μ.support ⊆ V.sets (r*2^n) ∧ f μ ≤ a^n*u := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [pow_zero,mul_one,one_mul]
      exact ⟨Law.pure 1,pure_sub (V.one rp),start⟩
    | succ n ih =>
      intro hn
      obtain ⟨μ,hμ,b⟩ := ih (by omega)
      have ge : r ≤ r*2^n := le_mul_of_one_le_right rp (one_le_pow₀ (by norm_num))
      have le : r*2^n ≤ r*2^N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) rp
      obtain ⟨ν,hν,e⟩ := bad (r*2^n) ge le μ hμ
      rw [show r*2^(n+1) = 2*(r*2^n) by ring,show a^(n+1)*u = a*(a^n*u) by ring]
      exact ⟨ν,hν,e.le.trans (mul_le_mul_of_nonneg_left b ap)⟩
  obtain ⟨μ,hμ,le⟩ := reach N le_rfl
  exact (not_lt_of_ge ((floor μ hμ).trans le)) last

end BabaiDiameter.Testing
