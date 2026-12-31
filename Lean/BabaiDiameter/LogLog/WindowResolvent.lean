import BabaiDiameter.LogLog.WindowResolventMotion

/-! Transfer of the capped conjugacy energy through geometric averaging. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Window
open Matrix Finset Real
variable {G : Type} [Group G] [Fintype G]

theorem displacement_mix {μ : Law G} (sym : SymmetricLaw μ) (v : G → ℝ) (y : G) :
    displacement (mix μ v) y ^ 2 ≤
      μ.ex (fun g => displacement v (g * y * g⁻¹) ^ 2) := by
  have p : increment (mix μ v) y =
      fun x => μ.ex (fun g => increment (rotateVector g v) y x) := by
    funext x
    simp only [increment, Pi.sub_apply, Law.ex_sub]
    rfl
  rw [← increment_norm, p]
  refine (l2_ex_le μ (fun g => increment (rotateVector g v) y)).trans_eq ?_
  simp only [increment_norm, conjugate_displacement]
  exact sym.ex_inv (fun g => displacement (rotateVector g v) y ^ 2) |>.symm

theorem mix_energy_transfer {μ : Law G} (sym : SymmetricLaw μ) (v : G → ℝ)
    (x : G) (ν : Law G) :
    ν.ex (quadratic (mix μ v) x 0) ≤ (convolve μ ν).ex (quadratic v x 0) := by
  rw [ex_convolve_right]
  apply ν.ex_mono
  intro g
  simp only [quadratic, add_zero]
  refine (displacement_mix sym v (g * x * g⁻¹)).trans_eq ?_
  simp only [_root_.mul_inv_rev, mul_assoc]

variable (σ : Law G) {a : ℝ} (ha : 1 < a) (sym : SymmetricLaw σ)
include sym

theorem mix_transfer (v : G → ℝ) (x : G) {b : ℝ} (lo : 0 ≤ b) :
    energy (mix (geometric σ ha) v) (geometric σ (show 1 < 2*a by linarith)) x b 0 ≤
      energy v (geometric σ (show 1 < 2*a by linarith)) x (b+1) 0 := by
  apply cappedMax_le lo
  intro ν hd
  have dom := (hd.convolve_left (geometric σ ha)).trans (exp_pos _).le (geometric_double σ ha)
  have bound : exp b * 2 ≤ exp (b+1) := by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1]) (exp_pos _).le
  exact (mix_energy_transfer (geometric_symmetric sym ha) v x ν).trans
    (le_cappedMax (by linarith only [lo]) (dom.mono bound) _)

theorem smooth_transfer (v : G → ℝ) (t : ℕ) (x : G) {b B : ℝ}
    (lo : 0 ≤ b) (room : b + (t:ℝ) ≤ B) :
    energy (smooth σ ha t v) (geometric σ (show 1 < 2*a by linarith)) x b 0 ≤
      energy v (geometric σ (show 1 < 2*a by linarith)) x B 0 := by
  induction t generalizing b with
  | zero => exact energy_mono v _ x lo (by simpa using room) _
  | succ t ih =>
    rw [smooth_succ]
    refine (mix_transfer σ ha sym _ x lo).trans (ih (by linarith only [lo]) ?_)
    rw [Nat.cast_succ] at room
    linarith only [room]

end BabaiDiameter.LogLog.Window
