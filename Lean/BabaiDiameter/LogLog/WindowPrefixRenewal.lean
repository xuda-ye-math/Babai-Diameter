import BabaiDiameter.LogLog.WindowPrefixSkip

/-! A renewal step at an arbitrary prefix. An extra letter costs two conjugate lengths. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Prefix
open Finset Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {A : Finset G}
  {x g s : G} {v : G → ℝ} {a h : ℝ}

noncomputable def orb (v : G → ℝ) (x g : G) : ℝ := displacement v (g * x * g⁻¹)

noncomputable def depth (h : ℝ) (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) * h

abbrev enlarged (A : Finset G) (x : G) := insert x (insert x⁻¹ A)

omit [DecidableEq G] in
theorem insert_cost (v : G → ℝ) (g x s w : G) :
    orb v x (g * s * w) ≤ 2 * orb v s g + orb v x (g * w) := by
  let c := g * s * g⁻¹
  let y := g * w * x * (g * w)⁻¹
  have eq : g * s * w * x * (g * s * w)⁻¹ = c * y * c⁻¹ := by unfold c y; group
  have b := displacement_mul v (c * y) c⁻¹
  rw [displacement_inv] at b
  rw [orb, eq]
  change _ ≤ 2 * displacement v c + displacement v y
  linarith only [b, displacement_mul v c y]

theorem one_step (hp : 0 ≤ h) (good : orb v x g ≤ h) (hs : s ∈ enlarged A x)
    (w : G) (n : ℕ) (bad : depth h (n + 1) < orb v x (g * (s * w))) :
    depth h n < orb v x (g * skip A s * w) := by
  have eq : depth h (n + 1) = depth h n + 2 * h := by
    rw [depth, depth, Nat.cast_succ]
    ring
  rw [eq, ← mul_assoc] at bad
  by_cases old : s ∈ A
  · rw [skip, ite_eq_left old]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) bad
  have small : orb v s g ≤ h := by
    rcases mem_insert.mp hs with rfl | hs
    · exact good
    rcases mem_insert.mp hs with rfl | hs
    · rw [orb, show g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ by group, displacement_inv]
      exact good
    exact (old hs).elim
  rw [skip, ite_eq_right old, mul_one]
  linarith only [small, bad, insert_cost v g x s w]

theorem renewal (ha : 1 < a) (new : (enlarged A x).Nonempty) (hp : 0 ≤ h)
    (n : ℕ) (u : G → ℝ) (nn : ∀ g, 0 ≤ u g)
    (bound : ∀ g, (geometric (unifOn (enlarged A x) new) ha).pr
      (fun w => depth h n < orb v x (g * w)) ≤ u g + survival a ^ n) (g : G) :
    (geometric (unifOn (enlarged A x) new) ha).pr
      (fun w => depth h (n + 1) < orb v x (g * w)) ≤
        ((if h < orb v x g then 1 else 0) +
          survival a * (unifOn (enlarged A x) new).ex (fun s => u (g * skip A s))) +
            survival a ^ (n + 1) := by
  let σ := unifOn (enlarged A x) new
  let μ := geometric σ ha
  have pos := survival_pos ha
  by_cases p : h < orb v x g
  · rw [ite_eq_left p]
    exact (μ.pr_le_one _).trans ((le_add_of_nonneg_right
      (mul_nonneg pos.le (σ.ex_nonneg _ (fun _ => nn _)))).trans
        (le_add_of_nonneg_right (by positivity)))
  rw [ite_eq_right p, zero_add, pow_succ', ← mul_add, Law.pr_eq, geometric_renewal,
    ex_convolve, mul_one]
  have stop : ¬depth h (n + 1) < orb v x g := by
    rw [depth]
    exact not_lt.mpr ((not_lt.mp p).trans (le_mul_of_one_le_left hp (by apply le_add_of_nonneg_left; positivity)))
  rw [ite_eq_right stop, mul_zero, zero_add]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have cmp := σ.ex_mono_support
    (φ := fun s => μ.pr (fun w => depth h (n + 1) < orb v x (g * (s * w))))
    (ψ := fun s => u (g * skip A s) + survival a ^ n) (by
      intro s hs
      rw [show σ = unifOn (enlarged A x) new from rfl, support_unifOn] at hs
      exact (μ.pr_mono (one_step hp (not_lt.mp p) hs · n)).trans (bound _))
  rw [Law.ex_add, Law.ex_const] at cmp
  simpa only [Law.pr_eq] using cmp

end BabaiDiameter.LogLog.Window.Prefix
