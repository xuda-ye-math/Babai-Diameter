import Shared.Probability.Basic
import BabaiDiameter.Foundations.Balls

/-! Convolution and domination of finite probability laws, with the left
increment convention for walks on a noncommutative group. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset Vtlean.NonVN
variable {α β : Type*} {G : Type*} [Group G] {c d : ℝ}

def Dominated (μ ν : Law α) (c : ℝ) : Prop := ∀ x, μ.mass x ≤ c * ν.mass x

namespace Dominated
variable {μ ν ρ : Law α}

theorem refl (μ : Law α) : Dominated μ μ 1 := fun _ => by rw [one_mul]

theorem mono (h : Dominated μ ν c) (le : c ≤ d) : Dominated μ ν d :=
  fun _ => (h _).trans (mul_le_mul_of_nonneg_right le (ν.mass_nonneg _))

theorem trans (h : Dominated μ ν c) (hc : 0 ≤ c) (k : Dominated ν ρ d) :
    Dominated μ ρ (c*d) := fun _ =>
  (h _).trans ((mul_le_mul_of_nonneg_left (k _) hc).trans_eq (mul_assoc _ _ _).symm)

theorem ex [Fintype α] (h : Dominated μ ν c) {f : α → ℝ} (nn : ∀ x, 0 ≤ f x) :
    μ.ex f ≤ c * ν.ex f := by
  rw [Law.ex_eq_sum_mass,Law.ex_eq_sum_mass,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (nn x)

theorem map [Fintype α] (h : Dominated μ ν c) (f : α → β) :
    Dominated (μ.map f) (ν.map f) c := by
  classical
  intro b
  rw [Law.mass_map,Law.mass_map,Law.pr_eq,Law.pr_eq]
  exact h.ex (fun x => by split <;> norm_num)

theorem of_point (x : α) (nn : 0 ≤ c) (lb : 1 ≤ c * μ.mass x) :
    Dominated (Law.pure x) μ c := by
  classical
  intro y
  rw [Law.mass_pure]
  split
  · next eq => rwa [← eq]
  · exact mul_nonneg nn (μ.mass_nonneg _)

end Dominated

noncomputable def convolve (μ ν : Law G) : Law G :=
  μ.bind fun a => ν.map (fun b => a*b)

theorem ex_convolve (μ ν : Law G) (f : G → ℝ) :
    (convolve μ ν).ex f = μ.ex fun a => ν.ex fun b => f (a*b) := rfl

theorem ex_convolve_right (μ ν : Law G) (f : G → ℝ) :
    (convolve μ ν).ex f = ν.ex fun b => μ.ex fun a => f (a*b) :=
  μ.ex_comm ν (fun a b => f (a*b))

theorem convolve_assoc (μ ν ρ : Law G) :
    convolve (convolve μ ν) ρ = convolve μ (convolve ν ρ) := by
  apply Law.ext'
  intro f
  simp only [ex_convolve,mul_assoc]

theorem convolve_point_right (μ : Law G) (x : G) :
    convolve μ (Law.pure x) = μ.map (fun a => a*x) := by
  apply Law.ext'
  intro f
  simp only [ex_convolve,Law.ex_pure,Law.ex_map]

theorem convolve_one (μ : Law G) : convolve μ (Law.pure 1) = μ := by
  apply Law.ext'
  intro f
  simp only [ex_convolve, Law.ex_pure,mul_one]

theorem one_convolve (μ : Law G) : convolve (Law.pure 1) μ = μ := by
  apply Law.ext'
  intro f
  simp only [ex_convolve, Law.ex_pure,one_mul]

theorem mass_convolve (μ ν : Law G) (x : G) :
    (convolve μ ν).mass x = μ.ex fun a => ν.mass (a⁻¹*x) := by
  rw [convolve,Law.mass_bind]
  apply congrArg μ.ex
  funext a
  simpa only [mul_inv_cancel_left] using
    ν.mass_map_of_injective (f := fun b => a*b) (fun _ _ eq => mul_left_cancel eq) (a⁻¹*x)

theorem mass_convolve_right (μ ν : Law G) (x : G) :
    (convolve μ ν).mass x = ν.ex fun b => μ.mass (x*b⁻¹) := by
  have rev : convolve μ ν = ν.bind fun b => μ.map fun a => a*b :=
    Law.ext' (fun f => ex_convolve_right μ ν f)
  rw [rev,Law.mass_bind]
  apply congrArg ν.ex
  funext b
  simpa only [inv_mul_cancel_right] using
    μ.mass_map_of_injective (f := fun a => a*b) (fun _ _ eq => mul_right_cancel eq) (x*b⁻¹)

theorem mass_translate (μ : Law G) (s x : G) :
    (μ.map (fun a => a*s)).mass x = μ.mass (x*s⁻¹) := by
  rw [← convolve_point_right,mass_convolve_right,Law.ex_pure]

theorem Dominated.convolve_right {μ ν : Law G} (h : Dominated μ ν c) (ρ : Law G) :
    Dominated (convolve μ ρ) (convolve ν ρ) c := by
  intro x
  rw [mass_convolve_right,mass_convolve_right,← Law.ex_const_mul]
  exact ρ.ex_mono (fun _ => h _)

theorem Dominated.convolve_left {μ ν : Law G} (h : Dominated μ ν c) (ρ : Law G) :
    Dominated (convolve ρ μ) (convolve ρ ν) c := by
  intro x
  rw [mass_convolve,mass_convolve,← Law.ex_const_mul]
  exact ρ.ex_mono (fun _ => h _)

noncomputable def steps (σ : Law G) : ℕ → Law G
  | 0 => Law.pure 1
  | n+1 => convolve σ (steps σ n)

theorem steps_succ_right (σ : Law G) (n : ℕ) :
    steps σ (n+1) = convolve (steps σ n) σ := by
  induction n with
  | zero => simp only [steps,convolve_one,one_convolve]
  | succ n ih =>
    change convolve σ (steps σ (n+1)) = _
    conv_lhs => rw [ih, ← convolve_assoc]
    rfl

theorem steps_add (σ : Law G) (n m : ℕ) :
    steps σ (n+m) = convolve (steps σ n) (steps σ m) := by
  induction n with
  | zero => rw [zero_add,steps,one_convolve]
  | succ n ih => rw [Nat.succ_add,steps,ih,← convolve_assoc,← steps]

end BabaiDiameter
