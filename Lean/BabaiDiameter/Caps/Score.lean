import BabaiDiameter.Moments.Retained

/-! Counting how many independent paired rows contribute a prescribed score. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
open Design
variable {α I : Type*} [Fintype I] {n : ℕ} (μ : Law α) (v : α → I → ℂ)
  (c : α → ℂ) (ν : Law (I → ℂ))

noncomputable def score (f : Draw I → ℝ) (x : Tape I n) := ∑ i, f (x i)

omit [Fintype I] in
theorem score_snoc (f : Draw I → ℝ) (x : Tape I n) (s : Draw I) :
    score f (Radial.append x s) = score f x + f s := by
  simp only [score,Fin.sum_univ_castSucc,Radial.append,Fin.snoc_castSucc,Fin.snoc_last]

theorem slot_share (f : Draw I → ℝ) (n : ℕ) :
    ((tapeLaw ν (n+1)).ex fun x => ‖polynomial μ v c x‖^2 * score f x) =
      (n+1:ℝ) * (ν.prod ν).ex (fun s => residual μ v (update v c s) ν n * f s) := by
  have last (m : ℕ) (d : α → ℂ) :
      ((tapeLaw ν (m+1)).ex fun x => ‖polynomial μ v d x‖^2 * score f x) =
        (ν.prod ν).ex (fun s => (tapeLaw ν m).ex
          fun x => ‖polynomial μ v (update v d s) x‖^2 * score f x) +
        (ν.prod ν).ex (fun s => residual μ v (update v d s) ν m * f s) := by
    unfold tapeLaw
    rw [Radial.ex_snoc,Law.ex_comm]
    simp only [score_snoc,polynomial_snoc,mul_add,Law.ex_add,Law.ex_mul_const,residual,tapeLaw]
  induction n generalizing c with
  | zero =>
    rw [last]
    simp [score]
  | succ n ih =>
    rw [last]
    simp only [ih,Law.ex_const_mul]
    have eq (s t : Draw I) : update v (update v c s) t = update v (update v c t) s := by
      funext a
      exact mul_right_comm _ _ _
    have swap :
        ((ν.prod ν).ex fun s => (ν.prod ν).ex
          fun t => residual μ v (update v (update v c s) t) ν n * f t) =
        (ν.prod ν).ex (fun t => residual μ v (update v c t) ν (n+1) * f t) := by
      rw [Law.ex_comm]
      apply Law.ex_congr
      intro t
      rw [residual_step,← Law.ex_mul_const]
      exact Law.ex_congr _ fun s => by rw [eq s t]
    rw [swap,Nat.cast_succ]
    ring

end BabaiDiameter.Moments
