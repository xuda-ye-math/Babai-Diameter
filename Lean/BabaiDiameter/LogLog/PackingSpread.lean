import BabaiDiameter.LogLog.PackingSpreadBudget

/-! A short word law makes almost all conditional point images diffuse. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

theorem spread {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Nonempty I]
    (p : G →* Equiv.Perm I) (A : Finset G) (ne : A.Nonempty) {B : ℝ}
    (bp : 10^30 ≤ B) (size : log (Fintype.card I) ≤ B)
    (columns : ∀ F : I → I → ℝ, (∀ i j, 0 ≤ F i j) → (∀ i, ∑ j, F i j = 1) →
      (∀ j, ∑ i, F i j = 1) → ∀ E : Finset G, E ⊆ A → ∀ ne : E.Nonempty, ∀ y ∈ A,
      ((Finset.univ.filter fun i => ∃ j, 1/B^200 < F i j).card:ℝ) ≤
        log (A.card:ℝ)-log (E.card:ℝ) + (Fintype.card I:ℝ)/B^20 +
        B^3000*(unifOn E ne).ex (fun x => ∑ i, ∑ j, (F (p x i) j - F (p y i) j)^2))
    (σ : Law (Finset I)) (symm : ∀ e : Equiv.Perm I, σ.map (fun S => S.image e) = σ)
    (cost : σ.ex (fun S => (S.card:ℝ)) ≤ 3*(Fintype.card I:ℝ)/B^10) :
    ∃ μ : Law G, μ.support ⊆ Vtlean.NonVN.ball A (B^4000) ∧
      σ.ex (fun S => μ.ex (fun x => ((Finset.univ.filter fun i =>
        ∃ j, 1/B^200 < prediction p μ S x i j).card:ℝ))) ≤ (Fintype.card I:ℝ)/B^8 := by
  have b1 : 1 ≤ B := by linarith only [bp]
  have b0 := zero_lt_one.trans_le b1
  obtain ⟨μ,sub,drop⟩ := Spread.plateau p A σ (unifOn A ne)
    (by rw [support_unifOn]) bp
  refine ⟨μ,sub,(Spread.comparison p μ ne b0 columns σ symm).trans ?_⟩
  have fit : B^9*B^3000 ≤ B^3999 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ b1 (by decide)
  exact Spread.budget bp (Nat.cast_nonneg _)
    (σ.ex_nonneg _ (fun _ => Nat.cast_nonneg _)) cost size
    (U := B^3000) (by positivity) fit drop

end BabaiDiameter.LogLog.Packing
