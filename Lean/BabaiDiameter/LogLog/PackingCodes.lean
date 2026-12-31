import BabaiDiameter.LogLog.PackingCodesRelation

/-! Equal codes force small mean square variation of all the observables.
The code stores target indices, so no coordinate-dependent discretization is needed. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Real Finset
open scoped Classical

namespace Codes
variable {k : ℝ}

theorem good_cost (big : 10^30 ≤ k) {z : ℝ} (zn : 0 ≤ z)
    (le : z ≤ 4*(4/k^30)+1/k^25) : z^2 ≤ 289/k^30 := by
  have kp : 1 ≤ k := by linarith
  have pos := zero_lt_one.trans_le kp
  have drop := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (pow_pos pos _)
    (pow_le_pow_right₀ kp (by decide : 25 ≤ 30))
  have t : z ≤ 17/k^25 := by
    apply le.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left drop (by norm_num : (0:ℝ) ≤ 4)) le_rfl).trans
    rw [← mul_div_assoc,← add_div]
    norm_num
  apply (pow_le_pow_left₀ zn t 2).trans
  rw [div_pow,← pow_mul,show (17:ℝ)^2 = 289 by norm_num]
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos pos _)
    (pow_le_pow_right₀ kp (by decide))

theorem average {Ω : Type} (μ : Law Ω) (big : 10^30 ≤ k) {bad : Ω → Prop}
    (rare : μ.pr bad ≤ 6/k^30) (φ : Ω → ℝ) (nn : ∀ a, 0 ≤ φ a)
    (all : ∀ a, φ a ≤ 2)
    (good : ∀ a, ¬ bad a → φ a ≤ 4*(4/k^30)+1/k^25) :
    μ.ex (fun a => φ a ^ 2) ≤ 1/k^20 := by
  have kp : 1 ≤ k := by linarith only [big]
  have pos := zero_lt_one.trans_le kp
  have est : μ.ex (fun a => φ a ^ 2) ≤ 289/k^30+4*μ.pr bad := by
    rw [Law.pr,← Law.ex_const_mul,← Law.ex_const μ (289/k^30),← Law.ex_add]
    apply μ.ex_mono
    intro a
    by_cases h : bad a
    · simp only [h,↓reduceIte,mul_one]
      apply (pow_le_pow_left₀ (nn a) (all a) 2).trans
      rw [show (2:ℝ)^2 = 4 by norm_num]
      exact le_add_of_nonneg_left (by positivity)
    · simp only [h,↓reduceIte,mul_zero,add_zero]
      exact good_cost big (nn a) (good a h)
  apply est.trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left rare (by norm_num : (0:ℝ) ≤ 4))).trans
  rw [← mul_div_assoc,← add_div,div_le_div_iff₀ (pow_pos pos _) (pow_pos pos _),one_mul]
  apply le_trans _ (pow_le_pow_right₀ kp (by decide : 21 ≤ 30))
  rw [pow_succ' k 20]
  exact mul_le_mul_of_nonneg_right (by linarith only [big]) (by positivity)

end Codes

theorem codes {G I J Ω : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype Ω] (V : BallSystem G) {t : ℕ} (sol : Layers.term (⊤ : Subgroup G) t = ⊥)
    (μ : Law Ω) (τ : Ω → I) (p : Law I) (push : μ.map τ = p) (pp : ∀ i, 0 < p.mass i)
    (ρ : I → I → ℝ) (nn : ∀ i j, 0 ≤ ρ i j) (refl : ∀ i, ρ i i = 0)
    (symm : ∀ i j, ρ i j = ρ j i) (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l)
    (diam : ∀ i j, ρ i j ≤ 2) {k d B M : ℝ} (big : 10^30 ≤ k) (dp : 1 ≤ d)
    (size : (Fintype.card I:ℝ) ≤ d) (upper : Real.log d ≤ k^2/10)
    (kb : k^2 ≤ B) (dep : (2:ℝ)^t ≤ B) (huge : B^10000000 ≤ M)
    (psd : ∀ c : I → ℝ, 0 ≤ ∑ i, ∑ j, c i*c j*Real.exp (-(ρ i j)^2*k^80))
    (R : G → I → I → Prop)
    (dist : ∀ g ∈ V.sets (2*M), ∀ i j a c, R g i j → R g a c → |ρ i a-ρ j c| ≤ 1/M^1000)
    (couple : ∀ g ∈ V.sets (2*M), ∀ h ∈ V.sets (2*M), h*g ∈ V.sets (2*M) →
      ∃ ν : Law (I × I × I), ν.map Prod.fst = p ∧ ν.map (fun x => x.2.1) = p ∧
      ν.map (fun x => x.2.2) = p ∧ ν.pr (fun x => ¬ (R g x.1 x.2.1 ∧ R h x.2.1 x.2.2 ∧
        R (h*g) x.1 x.2.2)) ≤ 1/M^1000)
    (_few : (Fintype.card J:ℝ) ≤ k) (f : G → Ω → J → ℂ) (unit : ∀ g ∈ V.sets 2, ∀ a j, ‖f g a j‖ = 1)
    (good : G → Ω → Prop) (exc : ∀ g ∈ V.sets 2, μ.pr (fun a => ¬ good g a) ≤ 1/k^30)
    (o : G → Ω → I) (related : ∀ g ∈ V.sets 2, ∀ a, good g a → R g (τ a) (o g a))
    (close : ∀ g ∈ V.sets 2, ∀ a, good g a → ∀ h ∈ V.sets 2, ∀ b, good h b → ∀ j,
      ‖f g a j-f h b j‖ ≤ 4*ρ (o g a) (o h b) + 1/k^25) :
    ∃ (C : Type) (_ : Fintype C) (c : G → C),
      Real.log (((V.sets 2).image c).card:ℝ) ≤ 10^28*d ∧
      ∀ g ∈ V.sets 2, ∀ h ∈ V.sets 2, c g = c h → ∀ j,
        μ.ex (fun a => ‖f g a j-f h a j‖^2) ≤ 1/k^20 := by
  obtain ⟨C,ft,c,count,act⟩ := Codes.relation V sol p pp ρ nn refl symm tri diam
    big dp size upper kb dep huge psd R dist couple
  refine ⟨C,ft,c,count,?_⟩
  intro g hg h hh eq j
  let failed (i : I) := ¬∀ y z, R g i y → R h i z → ρ y z ≤ 4/k^30
  have l : μ.pr (fun a => failed (τ a)) ≤ 4/k^30 := by
    rw [← Law.pr_map μ τ failed,push]
    exact act g hg h hh eq
  let bad (a : Ω) := ¬ good g a ∨ ¬ good h a ∨ failed (τ a)
  have rare : μ.pr bad ≤ 6/k^30 := by
    apply le_trans ((μ.pr_or_le _ _).trans (add_le_add (exc g hg)
      ((μ.pr_or_le _ _).trans (add_le_add (exc h hh) l))))
    rw [← add_div,← add_div]
    norm_num
  apply Codes.average μ big rare (fun a => ‖f g a j-f h a j‖) (fun a => norm_nonneg _)
  · intro a
    exact (norm_sub_le _ _).trans_eq (by rw [unit g hg,unit h hh]; norm_num)
  intro a ok
  have ag : good g a := not_not.mp (fun n => ok (.inl n))
  have ah : good h a := not_not.mp (fun n => ok (.inr (.inl n)))
  have hit : ∀ y z, R g (τ a) y → R h (τ a) z → ρ y z ≤ 4/k^30 :=
    not_not.mp (fun n => ok (.inr (.inr n)))
  exact (close g hg a ag h hh a ah j).trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (hit _ _ (related g hg a ag) (related h hh a ah)) (by norm_num)) le_rfl)

end BabaiDiameter.LogLog.Packing
