import BabaiDiameter.LogLog.PackingWalkLength

/-! Short simultaneous detection on permutation actions with large stabilizer orbits. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

private theorem probability_bound {B : ℝ} {t : ℕ} (bp : 1000 ≤ B) (dep : (2:ℝ)^t ≤ B) :
    1/B^5 ≤ 1/(2*4^t) := by
  have b1 : 1 ≤ B := by linarith only [bp]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ = 2*((2:ℝ)^t)^2 := by rw [← pow_mul,Nat.mul_comm t,pow_mul]; norm_num
    _ ≤ B*B^2 := mul_le_mul (by linarith only [bp])
      (pow_le_pow_left₀ (by positivity) dep 2) (sq_nonneg _) (by linarith only [b1])
    _ = B^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ b1 (by decide)

set_option maxRecDepth 4096 in
private theorem cost_bound {B : ℝ} {t : ℕ} (bp : 1000 ≤ B) (dep : (2:ℝ)^t ≤ B) :
    B^401*128^t ≤ B^500 := by
  have b1 : 1 ≤ B := by linarith only [bp]
  have b0 := zero_le_one.trans b1
  rw [show (128:ℝ) = 2^7 by norm_num,← pow_mul,Nat.mul_comm 7 t,pow_mul]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) dep 7)
    (pow_nonneg b0 401)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ b1 (by decide)

/-- One law on short words in the given derived term detects all small rich actions. -/
theorem walk {G : Type} [Group G] [Finite G] (X : Finset G) {B : ℝ} (bp : 1000 ≤ B)
    (size : (X.card:ℝ) ≤ B^100) (gen : Subgroup.closure (X:Set G) = ⊤)
    {t : ℕ} (dep : (2:ℝ)^t ≤ B) :
    ∃ μ : Law G, (∀ g ∈ μ.support, g ∈ Vtlean.NonVN.ball X (B^500) ∧
      g ∈ Layers.term (⊤ : Subgroup G) t) ∧
      ∀ (n : ℕ), 100 ≤ n → (n:ℝ) ≤ B^3 → ∀ p : G →* Equiv.Perm (Fin n),
      (∀ i j, ∃ g, p g i = j) →
      (∀ S : Finset (Fin n), S.card ≤ 3 → ∀ b : Fin n, b ∉ S →
        100 ≤ Nat.card {y : Fin n // ∃ g, (∀ z ∈ S, p g z = z) ∧ p g b = y}) →
      1/B^5 ≤ μ.pr (fun g => p g ≠ 1) := by
  obtain ⟨μ,sub,mix⟩ := mixing_word X bp size gen
  refine ⟨rounds μ t,?_,?_⟩
  · intro g hg
    have b0 : 0 ≤ B := by linarith only [bp]
    obtain ⟨l,m⟩ := rounds_mem (pow_nonneg b0 401) sub t g hg
    exact ⟨ball_mono (cost_bound bp dep) l,m⟩
  · intro n large small p transitive outside
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    let : MulAction G (Fin n) := MulAction.compHom _ p
    have rich : Rich G (Fin n) := ⟨by rwa [Fintype.card_fin],transitive,outside⟩
    have card : (Fintype.card (Fin n):ℝ) ≤ B^3 := by rwa [Fintype.card_fin]
    apply ((probability_bound bp dep).trans (mix.success bp card rich t)).trans
    apply Law.pr_mono
    intro g hg eq
    have e : fixedRatio (Fin n) g = 1 := by
      apply Law.pr_eq_one
      intro a
      change p g a = a
      rw [eq,Equiv.Perm.one_apply]
    linarith only [e,hg]

end BabaiDiameter.LogLog.Packing
