import BabaiDiameter.LogLog.OrderMeanTrace

/-! Keep all labels whose two even-power traces are small at every
positive index below the prescribed order. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real Finset
open scoped Classical ComplexOrder MatrixOrder

theorem regular {G I J Λ : Type} [Group G] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype Λ]
    (U : G →* Matrix I I ℂ)
    (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (W : Matrix I J ℂ)
    (iso : Wᴴ*W=1) (ρ : Matrix I I ℂ) (st : Quantum.State ρ)
    {K : ℝ} (big : 10^30 ≤ K) (dom : W*Wᴴ ≤ (K^3*(Fintype.card J:ℝ)) • ρ)
    {t : ℕ} (tl : 2 ≤ t) (tu : (t:ℝ) ≤ K) (X H : Λ → G)
    (coeff : ∀ i j z z', Listed t (X i) (H i) z → Listed t (X j) (H j) z' → z ≠ z' →
      ‖trace (ρ*U (z⁻¹*z'))‖ ≤ 1/K^40) (μ : Law Λ)
    (tiny : ∀ z, μ.pr (fun i => Listed t (X i) (H i) z) ≤ 1/K^40) :
    μ.pr (fun i => ∀ l : ℕ, 0 < l → l < t → ∀ z,
      z = (X i)^l ∨ z = H i*(X i)^l*(H i)⁻¹ →
      ‖trace (Wᴴ*U z*W)‖ ≤ (Fintype.card J:ℝ)/K^12) ≥ 1/2 := by
  let R (i : Λ) := ∀ l : ℕ, 0 < l → l < t → ∀ z,
    z = (X i)^l ∨ z = H i*(X i)^l*(H i)⁻¹ →
    ‖trace (Wᴴ*U z*W)‖ ≤ (Fintype.card J:ℝ)/K^12
  let B (z : G) := (Fintype.card J:ℝ)/K^12 < ‖trace (Wᴴ*U z*W)‖
  let bad (l : ℕ) (i : Λ) := 0 < l ∧ (B (X i^l) ∨ B (H i*X i^l*(H i)⁻¹))
  have kp : 0 < K := (by exact_mod_cast (show 0 < t by omega) : 0 < (t:ℝ)).trans_le tu
  have one (l : ℕ) (hl : l ∈ range t) : μ.pr (bad l) ≤ 1/(4*K)+1/(4*K) := by
    by_cases lp : 0 < l
    · have a := Compression.position uni iso st big dom coeff μ tiny
        (fun i => X i^l) (fun _ => .inl ⟨l,lp,mem_range.mp hl,.inl rfl⟩)
      have b := Compression.position uni iso st big dom coeff μ tiny
        (fun i => H i*X i^l*(H i)⁻¹) (fun _ => .inl ⟨l,lp,mem_range.mp hl,.inr rfl⟩)
      exact (μ.pr_le_add (fun _ h => h.2)).trans (add_le_add a b)
    · exact (μ.pr_eq_zero (E:=bad l) (fun _ h => lp h.1)).trans_le (by positivity)
  have sub : μ.pr (fun i => ¬R i) ≤ μ.pr (fun i => ∃ l ∈ range t, bad l i) := by
    apply μ.pr_mono
    intro i hi
    unfold R at hi
    push Not at hi
    obtain ⟨l,lp,lt,z,e,h⟩ := hi
    refine ⟨l,mem_range.mpr lt,lp,?_⟩
    rcases e with rfl | rfl
    · exact .inl h
    · exact .inr h
  have p := sub.trans (μ.pr_exists_mem_le_card_mul _ one)
  rw [Law.pr_not,card_range] at p
  have cap : (t:ℝ)*(1/(4*K)+1/(4*K)) ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_right tu (by positivity : 0 ≤ 1/(4*K)+1/(4*K))).trans_eq
    field_simp
    norm_num
  change 1/2 ≤ μ.pr R
  linarith only [p,cap]

end BabaiDiameter.LogLog.Orders
