import BabaiDiameter.Caps.Subset
import BabaiDiameter.Radial.Hitting

/-! Convert a nonnegligible fraction of large correlations into the lower moment input. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α I : Type*} [Fintype I] {μ : Law α} {v : α → I → ℂ}
  {η t ζ : ℝ} {n : ℕ}

theorem small_loss (zp : 0 ≤ ζ) (zs : ζ ≤ 1/10) (tp : 0 ≤ t) :
    exp (-(8*ζ))*((1+ζ)*t) ≤ (1-3*ζ)*t := by
  rw [← mul_assoc,exp_neg]
  apply mul_le_mul_of_nonneg_right _ tp
  rw [inv_mul_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
    (by linarith : 0 ≤ 1-3*ζ))
  linarith only [zp,mul_le_mul_of_nonneg_left zs zp]

theorem compare_of_fraction (tp : 0 < t) (zp : 0 ≤ ζ) (zs : ζ ≤ 1/10)
    (many : exp (-(ζ*n)) ≤ (μ.prod μ).pr
      (fun a => (1-3*ζ)*t ≤ ‖ip (v a.1) (v a.2)‖))
    (upper : correlation μ v (4*n) ≤ ((1+ζ)*t)^(4*n)) :
    Comparable μ v n ((1+ζ)*t) (17*ζ*n) := by
  refine ⟨by positivity,?_,upper⟩
  rw [correlation,← Law.ex_prod μ μ (fun x => ‖ip (v x.1) (v x.2)‖^(2*n))]
  apply le_trans _ (Radial.event_lower _ _ (fun x => by positivity)
    (fun x hx => pow_le_pow_left₀ (by positivity)
      ((small_loss zp zs tp.le).trans hx) (2*n)))
  apply le_trans _ (mul_le_mul_of_nonneg_right many (by positivity))
  rw [mul_pow (exp _),← exp_nat_mul,← mul_assoc,← exp_add,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring_nf)

theorem PhaseNet.of_fraction {A : Finset α} {D : Finset ℂ}
    (net : PhaseNet η D) (a : A.Nonempty) (v : α → I → ℂ)
    (unit : ∀ i ∈ A, l2Norm (v i) = 1)
    (hp : 0 < η) (hs : η ≤ 1/10) (big : 10000 ≤ η^2*n)
    (tp : 0 < t) (zp : 0 < ζ) (zs : ζ ≤ η^3/10^10)
    (many : exp (-(ζ*n)) ≤ ((unifOn A a).prod (unifOn A a)).pr
      (fun b => (1-3*ζ)*t ≤ ‖ip (v b.1) (v b.2)‖))
    (upper : correlation (unifOn A a) v (4*n) ≤ ((1+ζ)*t)^(4*n))
    (space : 2*n + log (D.card:ℝ) ≤ log (A.card:ℝ) / 10) :
    ∃ B : Finset α, ∃ b : B.Nonempty, B ⊆ A ∧
      9/10 * log (A.card:ℝ) ≤ log (B.card:ℝ) ∧
      (1-3*η)*t ≤ l2Norm (sumVec (unifOn B b) v (fun _ => 1))^2 := by
  have up : ζ ≤ 1/10 := by
    linarith only [zs,pow_le_pow_left₀ hp.le hs 3]
  have loss : 17*ζ*n ≤ η^3*n/10^7 := by
    linarith only [mul_le_mul_of_nonneg_right zs (Nat.cast_nonneg n),
      mul_nonneg zp.le (Nat.cast_nonneg n)]
  obtain ⟨B,b,sub,vol,good⟩ := net.large_subset a v unit
    (compare_of_fraction tp zp.le up many upper) hp (by linarith) big loss space
  refine ⟨B,b,sub,vol,le_trans ?_ good⟩
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left tp.le (by linarith)) (by linarith)

end BabaiDiameter.Moments
