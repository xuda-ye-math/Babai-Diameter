import BabaiDiameter.Walk.Symmetric

/-! Reversibility and a comparison between geometric stopping scales. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real
variable {G : Type*} [Group G] [Fintype G] {σ : Law G} {a b : ℝ}

omit [Fintype G] in
theorem symmetric_of_ex (μ : Law G) (h : ∀ f : G → ℝ, (μ.ex fun g => f g⁻¹) = μ.ex f) :
    SymmetricLaw μ := by
  classical
  intro g
  simp only [Law.mass,Law.pr_eq]
  rw [← h (fun x => if x = g then 1 else 0)]
  exact μ.ex_congr fun _ => by simp [inv_eq_iff_eq_inv]

theorem symmetric_steps (symm : SymmetricLaw σ) (n : ℕ) : SymmetricLaw (steps σ n) := by
  induction n with
  | zero =>
    apply symmetric_of_ex
    intro f
    simp [steps]
  | succ n ih =>
    apply symmetric_of_ex
    intro f
    calc
      _ = σ.ex (fun g => (steps σ n).ex fun x => f (x⁻¹*g⁻¹)) := by
        rw [steps,ex_convolve]
        simp only [mul_inv_rev]
      _ = σ.ex (fun g => (steps σ n).ex fun x => f (x*g)) := by
        rw [← symm.ex_inv (fun g => (steps σ n).ex fun x => f (x*g))]
        exact σ.ex_congr fun g => ih.ex_inv (fun x => f (x*g⁻¹))
      _ = _ := by rw [steps_succ_right,ex_convolve_right]

theorem geometric_symmetric (symm : SymmetricLaw σ) (ha : 1 < a) :
    SymmetricLaw (geometric σ ha) := by
  apply symmetric_of_ex
  intro f
  exact (ex_geometric σ ha (fun x => f x⁻¹)).unique
    ((ex_geometric σ ha f).congr_fun (fun n => by rw [(symmetric_steps symm n).ex_inv]))

theorem geometric_shorter (σ : Law G) (ha : 1 < a) (hb : 1 < b) (le : a ≤ b) :
    Dominated (geometric σ ha) (geometric σ hb) (b/a) := by
  intro g
  have ap := zero_lt_one.trans ha
  have bp := zero_lt_one.trans hb
  have s : survival a ≤ survival b := sub_le_sub_left (one_div_le_one_div_of_le ap le) _
  apply hasSum_le _ (mass_geometric σ ha g) ((mass_geometric σ hb g).mul_left (b/a))
  intro n
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Law.mass_nonneg _ _)
  unfold lengthWeight
  rw [← mul_assoc,show b/a*(1/b) = 1/a by field_simp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (survival_pos ha).le s n) (by positivity)

end BabaiDiameter
