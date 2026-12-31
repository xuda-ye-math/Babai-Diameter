import BabaiDiameter.LogLog.QuantumSequentialSteps

/-! Sum the entropy losses. The test parameter is left arbitrary until
the end, when it is chosen to be the excess correlation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Sequential

variable {I Z : Type} [Fintype I] [DecidableEq I] {μ : Law Z}
  {A T : Z → Matrix I I ℂ} {P ξ t : ℝ}

theorem Control.account (c : Control μ A T P ξ) (ht : 0 ≤ t) (n : ℕ) :
    2*t*n*(hit μ A T 1 - n*((1/P)*Fintype.card I) - ξ*Fintype.card I) ≤
      2*((Fintype.card I:ℝ) * Real.log (Fintype.card I)) + n*t^2*Fintype.card I := by
  let w := (1/P)*(Fintype.card I:ℝ)
  let d := (Fintype.card I:ℝ)
  let v (i : ℕ) := walk μ A i potential
  have wp : 0 ≤ w := mul_nonneg (one_div_nonneg.mpr (zero_le_one.trans c.pp)) (Nat.cast_nonneg _)
  have sum (i : ℕ) (le : i ≤ n) :
      2*t*i*(hit μ A T 1 - n*w - ξ*d) ≤ 2*(v 0 - v i) + i*t^2*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      have il := Nat.le_of_succ_le le
      have h := (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr il) wp)
        (hit μ A T 1)).trans (c.right_bound i)
      have a := (mul_le_mul_of_nonneg_left (sub_le_sub_right h (ξ*d))
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)).trans (c.left_bound ht i)
      rw [Nat.cast_succ]
      change 2*t*(hit μ A T 1 - n*w - ξ*d) ≤ 2*(v i - v (i+1)) + t^2*d at a
      linarith only [a,ih il]
  have top : v 0 ≤ (Fintype.card I:ℝ) * Real.log (Fintype.card I) := by
    change cost (gram (1:Matrix I I ℂ)) ≤ _
    apply (cost_bounds (gram_pos _)).2.trans_eq
    rw [← mass,mass_one]
  have low : 0 ≤ v n := walk_potential_nonneg μ A n
  apply (sum n le_rfl).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    ((sub_le_self _ low).trans top) (by norm_num)) _

theorem optimize {d n h : ℝ} (hd : 1 ≤ d) (hn : 0 < n) (hp : 1 ≤ P)
    (all : ∀ t : ℝ, 0 ≤ t →
      2*t*n*(h - n*((1/P)*d) - ξ*d) ≤ 2*(d * Real.log d) + n*t^2*d) :
    h/d ≤ ξ + n/P + 10*Real.sqrt (Real.log d/n) := by
  have pd := zero_lt_one.trans_le hd
  have pp := zero_lt_one.trans_le hp
  let x := h/d - (ξ + n/P)
  rw [← sub_le_iff_le_add']
  change x ≤ _
  rcases le_total x 0 with hx|hx
  · exact hx.trans (by positivity)
  have e : h - n*((1/P)*d) - ξ*d = x*d := by
    unfold x
    field_simp
    ring
  have a := all x hx
  rw [e] at a
  have b : x^2 ≤ 2*Real.log d/n := by
    rw [le_div_iff₀ hn]
    apply (mul_le_mul_iff_left₀ pd).mp
    linarith only [a]
  have log := Real.log_nonneg hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (div_nonneg log hn.le),← mul_div_assoc]
  exact b.trans (div_le_div_of_nonneg_right (by linarith only [log]) hn.le)

end Sequential

theorem sequential {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (μ : Law Z) (A T : Z → Matrix I I ℂ)
    (sa : ∀ z ∈ μ.support, (A z).IsHermitian ∧ (A z).opNorm ≤ 1)
    (st : ∀ z ∈ μ.support, (T z).IsHermitian ∧ (T z).opNorm ≤ 1)
    {P ξ : ℝ} (pp : 1 ≤ P) (small : 2*(Fintype.card I:ℝ) ≤ P)
    (weak : ∀ θ : Matrix I I ℂ, State θ → μ.ex (fun z => ‖(θ*T z).trace‖) ≤ ξ)
    (comm : ∀ y ∈ μ.support, μ.ex (fun z => (A z*T y - T y*A z).opNorm) ≤ 1/P^4)
    (n : ℕ) (np : 1 ≤ n) :
    μ.ex (fun z => (A z*T z).trace.re) / (Fintype.card I:ℝ) ≤
      ξ + (n:ℝ)/P + 10*Real.sqrt (Real.log (Fintype.card I) / (n:ℝ)) := by
  have c : Sequential.Control μ A T P ξ := ⟨sa,st,pp,small,weak,comm⟩
  rw [← Sequential.hit_one]
  exact Sequential.optimize (by exact_mod_cast Fintype.card_pos (α:=I))
    (by exact_mod_cast np) pp (fun _ ht => c.account ht n)

end BabaiDiameter.LogLog.Quantum
