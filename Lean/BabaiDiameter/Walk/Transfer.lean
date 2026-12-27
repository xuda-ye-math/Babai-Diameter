import BabaiDiameter.Walk.Reversal

/-! A finite-measure version of the endpoint transfer inequality. It
avoids conditioning on the length of the path and has no boundary term. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Finset

variable {G : Type*} [Group G] [Fintype G] {a B : ℝ} {σ τ : Law G}

theorem antisymmetric_pairing (e d : G → G → ℝ) (hd : ∀ g s, d (s*g) s⁻¹ = -d g s) :
    ∑ g, ∑ s, (e g s - e (s*g) s⁻¹) * d g s = 2 * ∑ g, ∑ s, e g s * d g s := by
  have h := reverse_sum fun g s => e g s * d g s
  simp only [hd,mul_neg,sum_neg_distrib] at h
  simp only [sub_mul,sum_sub_distrib]
  linarith only [h]

theorem symmetric_pairing (e d : G → G → ℝ) (hd : ∀ g s, d (s*g) s⁻¹ = -d g s) :
    ∑ g, ∑ s, (e g s + e (s*g) s⁻¹) * d g s ^ 2 = 2 * ∑ g, ∑ s, e g s * d g s ^ 2 := by
  have h := reverse_sum fun g s => e g s * d g s ^ 2
  simp only [hd,neg_sq] at h
  simp only [add_mul,sum_add_distrib]
  linarith only [h]

namespace Tilt
variable (T : Tilt σ τ a B)

theorem pairing_bound (symm : SymmetricLaw σ) (d : G → G → ℝ)
    (hd : ∀ g s, d (s*g) s⁻¹ = -d g s) :
    (∑ g, ∑ s, T.edge g s * d g s)^2 ≤
      (τ.ex T.score - T.score 1) * ∑ g, ∑ s, T.edge g s * d g s ^ 2 := by
  let e := T.edge
  let L := fun g s => log (e g s) - log (e (s*g) s⁻¹)
  have hL (g s : G) : L (s*g) s⁻¹ = - L g s := by simp [L]
  let r := fun p : G × G => (e p.1 p.2 - e (p.2*p.1) p.2⁻¹) * d p.1 p.2
  let f := fun p : G × G => (e p.1 p.2 - e (p.2*p.1) p.2⁻¹) * L p.1 p.2
  let q := fun p : G × G => (e p.1 p.2 + e (p.2*p.1) p.2⁻¹) * d p.1 p.2 ^ 2
  have cs : (∑ p, r p)^2 ≤ (∑ p, f p) * ∑ p, q p := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · rintro ⟨g,s⟩ _
      exact information_nonneg _ _ (T.reverse_support symm g s)
        (T.edge_nonneg _ _) (T.edge_nonneg _ _)
    · rintro ⟨g,s⟩ _
      exact mul_nonneg (add_nonneg (T.edge_nonneg _ _) (T.edge_nonneg _ _)) (sq_nonneg _)
    · rintro ⟨g,s⟩ _
      dsimp [r,f,q]
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (information_sq (T.edge_nonneg _ _)
        (T.edge_nonneg _ _) (T.reverse_support symm g s)) (sq_nonneg _)
  simp only [Fintype.sum_prod_type,r,f,q] at cs
  rw [antisymmetric_pairing e d hd,antisymmetric_pairing e L hL,symmetric_pairing e d hd] at cs
  have te : ∑ g, ∑ s, e g s * L g s = τ.ex T.score - T.score 1 := by
    simp only [e,L,T.edge_gradient symm,T.balance]
  rw [te] at cs
  change (∑ g, ∑ s, e g s * d g s)^2 ≤ _ * ∑ g, ∑ s, e g s * d g s ^ 2
  linarith only [cs]

theorem endpoint (symm : SymmetricLaw σ) (f : G → ℝ) :
    (τ.ex f - f 1)^2 ≤ (2*B + log (Fintype.card G)) *
      ∑ g, ∑ s, T.edge g s * (f (s*g) - f g)^2 := by
  have h := T.pairing_bound symm (fun g s => f (s*g) - f g) (by intros; simp)
  rw [T.balance] at h
  exact h.trans (mul_le_mul_of_nonneg_right T.score_change
    (sum_nonneg fun g _ => sum_nonneg fun s _ => mul_nonneg (T.edge_nonneg _ _) (sq_nonneg _)))

theorem endpoint_envelope (symm : SymmetricLaw σ) (hB : 0 ≤ B) (f w : G → ℝ)
    (h : ∀ g s, 0 < σ.mass s → (f (s*g) - f g)^2 ≤ w g) (nw : ∀ g, 0 ≤ w g) :
    (τ.ex f - f 1)^2 ≤ (2*B + log (Fintype.card G)) * ∑ g, T.occupation g * w g := by
  have p : 0 ≤ log (Fintype.card G) :=
    log_nonneg (by exact_mod_cast Fintype.card_pos (α:=G))
  apply (T.endpoint symm f).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro g _
  apply le_trans _ (mul_le_mul_of_nonneg_right (T.row_le g) (nw g))
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  rcases (T.edge_nonneg g s).eq_or_lt with z|hp
  · rw [← z,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h g s (T.letter hp)) hp.le

end Tilt
end BabaiDiameter
