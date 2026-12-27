import BabaiDiameter.Walk.Resolvent

/-! Translation costs grow exponentially in word length, with no dependence
on the order of the group or on the starting point. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] {a : ℝ} {A : Finset G}

theorem geometric_origin (σ : Law G) (ha : 1 < a) : 1/a ≤ (geometric σ ha).mass 1 := by
  classical
  rw [geometric_mass_right, Law.mass_pure, ite_eq_left rfl, mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (survival_pos ha).le (Law.mass_nonneg _ _))

theorem geometric_letter (ha : 1 < a) (large : 2 ≤ a) (ne : A.Nonempty)
    {s : G} (hs : s ∈ A) (x : G) :
    (geometric (unifOn A ne) ha).mass x ≤
      (2 * A.card) * (geometric (unifOn A ne) ha).mass (x*s) := by
  classical
  let σ := unifOn A ne
  let μ := geometric σ ha
  have bd := σ.mass_mul_le_ex (φ := fun b => μ.mass (x*s*b⁻¹))
    (fun _ => μ.mass_nonneg _) s
  rw [mul_inv_cancel_right, ← mass_convolve_right] at bd
  have step : σ.mass s = 1 / A.card := by simp [σ,mass_unifOn,hs]
  rw [step] at bd
  have nn := μ.mass_nonneg x
  have cp : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  have half : 1/2 ≤ survival a := by
    unfold survival
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) large]
  have ap : 0 < a := by linarith
  have le : 1/2 * ((1 / A.card) * μ.mass x) ≤ μ.mass (x*s) :=
    (mul_le_mul half bd (by positivity) (survival_pos ha).le).trans
      ((le_add_of_nonneg_left (mul_nonneg (one_div_pos.mpr ap).le
        ((Law.pure (1:G)).mass_nonneg (x*s)))).trans_eq (geometric_mass_right σ ha (x*s)).symm)
  field_simp at le
  exact le.trans_eq (by change _ = 2 * (A.card:ℝ) * μ.mass (x*s); ring)

theorem geometric_word (ha : 1 < a) (large : 2 ≤ a) (adm : Admissible A)
    (w : List G) (letters : ∀ x ∈ w, x ∈ A ∨ x⁻¹ ∈ A) (x : G) :
    let μ := geometric (unifOn A ⟨1,adm.unit⟩) ha
    μ.mass x ≤ (2 * A.card)^w.length * μ.mass (x*w.prod) := by
  intro μ
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [List.forall_mem_cons] at letters
    have hs : s ∈ A := letters.1.elim id (fun h => inv_inv s ▸ adm.inv _ h)
    rw [List.length_cons,pow_succ',mul_assoc,List.prod_cons,← mul_assoc x]
    exact (geometric_letter ha large _ hs x).trans
      (mul_le_mul_of_nonneg_left (ih letters.2 (x*s)) (by positivity))

theorem geometric_translate (ha : 1 < a) (large : 2 ≤ a) (adm : Admissible A)
    {n : ℕ} {g : G} (hg : g ∈ ball A n) :
    let μ := geometric (unifOn A ⟨1,adm.unit⟩) ha
    Dominated (μ.map (fun x => x*g)) μ ((2*A.card)^n) ∧
      Dominated (Law.pure g) μ (a*(2*A.card)^n) := by
  intro μ
  obtain ⟨w,letters,len,rfl⟩ := (mem_ball_iff (Nat.cast_nonneg _)).mp hg
  have one : 1 ≤ (A.card:ℝ) := by
    exact_mod_cast (show 1 ≤ A.card from Finset.card_pos.mpr ⟨1,adm.unit⟩)
  have le (x : G) : μ.mass x ≤ (2*A.card)^n * μ.mass (x*w.prod) :=
    (geometric_word ha large adm w letters x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (Nat.cast_le.mp len)) (μ.mass_nonneg _))
  constructor
  · intro x
    rw [mass_translate]
    simpa only [inv_mul_cancel_right] using le (x*w.prod⁻¹)
  · have high := (geometric_origin _ ha).trans (le 1)
    rw [one_mul,div_le_iff₀ (by linarith : 0 < a),mul_comm _ a,← mul_assoc] at high
    have ap : 0 < a := by linarith
    exact Dominated.of_point _ (by positivity) high

end BabaiDiameter
