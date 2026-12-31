import BabaiDiameter.LogLog.QuantumPureEstimates

/-! Radii and accuracy needed to turn a law on the subgroup into a state
on the matrix space. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
  {V : BallSystem G} {M : G → Matrix ι ι ℂ} {P C : ℝ}

structure EnsembleData (V : BallSystem G) (M : G → Matrix ι ι ℂ) (P : ℝ) : Prop where
  large : 10^400 ≤ P
  base : LabelData V M P 1
  model : LocalModel (V.sets (P^600001)) (1/P^(10^7:ℕ)) M
  gap : ∀ g ∈ V.sets (P^600001), g ≠ 1 →
    ‖(M g).trace‖ ≤ (1-1/10^242)*Fintype.card ι

namespace EnsembleData

theorem of_model [Nonempty ι] (large : 10^400 ≤ P)
    (h : LocalModel (V.sets (P^(10^7:ℕ))) (1/P^(10^7:ℕ)) M)
    (dim : (Fintype.card ι:ℝ)^10 ≤ P) (size : log (Nat.card G) ≤ P)
    (gap : ∀ g ∈ V.sets (P^(10^7:ℕ)), g ≠ 1 →
      ‖(M g).trace‖ ≤ (1-1/10^242)*Fintype.card ι) : EnsembleData V M P := by
  have low : 10^30 ≤ P :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : (30:ℕ) ≤ 400)).trans large
  have hp : 1 ≤ P := by linarith only [low]
  have sub : V.sets (P^600001) ⊆ V.sets (P^(10^7:ℕ)) :=
    V.mono (pow_le_pow_right₀ hp (by decide))
  exact ⟨large,LabelData.of_model low h dim size le_rfl hp,
    h.restrict sub (V.one (by positivity)) (fun _ hx => V.inv hx) le_rfl,
    fun g hg => gap g (sub hg)⟩

variable (d : EnsembleData V M P)
include d

theorem short {x : G} (hx : x ∈ V.sets (3*P^100000)) : x ∈ V.sets (P^600000) := by
  have t : 3 ≤ P := by linarith only [hundred_le d.large]
  apply V.mono _ hx
  exact (mul_le_mul_of_nonneg_right t (pow_nonneg d.base.pos.le _)).trans
    ((pow_succ' P 100000).symm.le.trans (d.base.scale (by decide)))

theorem conjugate_mem {x u : G} (hx : x ∈ V.sets (3*P^100000)) (hu : u ∈ V.sets (P^600000)) :
    x*u*x⁻¹ ∈ V.sets (P^600001) := by
  apply d.base.domain (m:=3) (by linarith only [hundred_le d.large])
  have p := pow_nonneg d.base.pos.le 600000
  exact V.mono (le_of_eq (by ring : 2*P^600000+P^600000 = 3*P^600000))
    (V.conjugate p p (d.short hx) hu)

theorem kernel_error : (2 * (1/P^(10^7:ℕ)))^2 ≤ 1/P^1000000 := by
  have p := d.base.pos
  have scale := d.base.scale (by decide : (1000000:ℕ) ≤ 10^7)
  have small : 1/P^(10^7:ℕ) ≤ 1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by linarith only [hundred_le d.large] : 4 ≤ P)
      (le_self_pow₀ d.base.one (by decide))
  have bound (t : ℝ) (ht : 0 ≤ t) (s : t ≤ 1/4) : (2*t)^2 ≤ t := by nlinarith
  exact (bound _ (by positivity) small).trans (one_div_le_one_div_of_le (by positivity) scale)

theorem invariant_error :
    2 * (2 * (1/P^(10^7:ℕ))) + 2 * (1/P^350000) ≤ 1/P^300000 := by
  have p := d.base.pos
  have small : 1/P^(10^7:ℕ) ≤ 1/P^350000 := one_div_le_one_div_of_le
    (by positivity) (d.base.scale (by decide))
  have bound (x y : ℝ) (h : x ≤ y) : 2*(2*x) + 2*y ≤ 6*y := by linarith only [h]
  apply (bound _ _ small).trans
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hundred_le d.large] : 6 ≤ P)
    (pow_nonneg p.le 300000)).trans ((pow_succ' P 300000).symm.le.trans
      (d.base.scale (by decide)))

theorem coefficient_error :
    1 - 1/10^242 + 3 * (1/P^(10^7:ℕ)) + 1/10^242 * (1/2) ≤ 1 - 1/10^243 := by
  have p : (10:ℝ)^243 ≤ P :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : (243:ℕ) ≤ 400)).trans d.large
  have small : 1/P^(10^7:ℕ) ≤ 1/10^243 :=
    one_div_le_one_div_of_le (by positivity) (p.trans (le_self_pow₀ d.base.one (by decide)))
  have eq : (1:ℝ)/10^243 = 1/10^242/10 := by rw [div_div,← pow_succ]
  have bound (x y : ℝ) (h : x ≤ y/10) (p : 0 ≤ y) :
      1-y + 3*x + y*(1/2) ≤ 1 - y/10 := by linarith only [h,p]
  rw [eq] at small ⊢
  exact bound _ _ small (by positivity)

end EnsembleData
end BabaiDiameter.LogLog.Quantum
