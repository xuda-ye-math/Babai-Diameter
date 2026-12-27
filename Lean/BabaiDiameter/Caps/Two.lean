import BabaiDiameter.Caps.Log

/-! A dimension-free two-moment theorem for finite distributions of complex vectors. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α I : Type*} [Fintype I] {μ : Law α} {v : α → I → ℂ}
  {n : ℕ} {η t E : ℝ}

theorem two_moments (cmp : Comparable μ v n t E)
    (unit : ∃ w : I → ℂ, l2Norm w = 1) (hp : 0 < η) (hs : η ≤ 1)
    (big : 10000 ≤ η^2*n) (loss : E ≤ η^3*n/10^7) :
    ∃ w : I → ℂ, l2Norm w = 1 ∧
      exp (-(2*n)) < μ.pr (fun i => (1-η)*t < ‖ip (v i) w‖^2) := by
  by_contra! rare
  obtain ⟨ν,h⟩ := exists_design I
  let R := ⌈η^2*n/10000⌉₊
  have le : η^2*(n:ℝ) ≤ n :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ hp.le hs)
  have rn : R ≤ n := Nat.ceil_le.mpr (by linarith only [big,le])
  have np : 0 < (n:ℝ) := by linarith only [le,big]
  have gap : 2*E < (η/10)/4*R := by
    have b : η^2*n/10000 ≤ (R:ℝ) := Nat.le_ceil _
    linarith only [mul_le_mul_of_nonneg_left b hp.le,loss,
      (show 0 < η^3*(n:ℝ) by positivity)]
  obtain ⟨r,k,eq,hr,near⟩ := cmp.early h rn gap
  obtain ⟨a,ha⟩ := unit
  have bad := cap_constraint h ha cmp eq (by positivity : 0 ≤ η/100)
    (by linarith only [hs]) (by positivity) hs near rare
  have rs : (r:ℝ) < η^2*n/10000 := Nat.lt_ceil.mp hr
  have nk : (n:ℝ) = (r:ℝ) + ((k+1:ℕ):ℝ) := by exact_mod_cast eq
  have half : (n:ℝ)/2 ≤ ((k+1:ℕ):ℝ) := by linarith only [rs,nk,le,np]
  have small : η^3*n ≤ η^2*n := by
    rw [pow_succ η 2]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hs)
      (Nat.cast_nonneg _)
  linarith only [bad,rs,small,loss,big,mul_le_mul_of_nonneg_left half (sq_nonneg η)]

theorem cap_exists (μ : Law α) (v : α → I → ℂ)
    (unit : ∀ i, l2Norm (v i) = 1) (hp : 0 < η) (hs : η ≤ 1)
    (big : 10000 ≤ η^2*n) (tp : 0 < t)
    (lower : exp (-(η^3*n/10^7))*t^(2*n) ≤ correlation μ v (2*n))
    (upper : correlation μ v (4*n) ≤ t^(4*n)) :
    ∃ w : I → ℂ, l2Norm w = 1 ∧
      exp (-(2*n)) < μ.pr (fun i => (1-η)*t < ‖ip (v i) w‖^2) :=
  two_moments ⟨tp,lower,upper⟩ ⟨_,unit μ.nonempty.some⟩ hp hs big le_rfl

end BabaiDiameter.Moments
