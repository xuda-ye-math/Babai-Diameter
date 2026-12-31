import BabaiDiameter.LogLog.BridgeUnitaryModel

/-! A single displaced generator supplies the lower dimension bound. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix
open scoped Classical ComplexOrder

namespace Compression
variable {s : Scales} {x : Stage s}

theorem generator (pos : 0 < x.base) :
    ∃ g ∈ x.balls.sets ((s.R:ℝ)^(1/8:ℝ)), g ≠ 1 := by
  have lt : 1 < ((x.balls.sets 1).card:ℝ) := by
    rw [←log_lt_log_iff zero_lt_one
      (Nat.cast_pos.mpr (x.balls.positive zero_le_one)),log_one]
    exact pos
  obtain ⟨g,hg,n⟩ := Finset.exists_mem_ne (Nat.one_lt_cast.mp lt) 1
  exact ⟨g,x.balls.mono (one_le_rpow s.R1 (by norm_num)) hg,n⟩

theorem size_of_motion {f R n : ℝ} {i : ℕ} (fp : 0 ≤ f) (large : 4 ≤ R) (nn : 0 ≤ n)
    (h : √f / R^i < 2*√n) : f/R^(i*2+1) ≤ n := by
  have rp : 0 < R := by linarith only [large]
  have k := pow_le_pow_left₀ (by positivity) ((div_lt_iff₀ (pow_pos rp i)).mp h).le 2
  rw [sq_sqrt fp,mul_pow,mul_pow,sq_sqrt nn,←pow_mul] at k
  rw [div_le_iff₀ (by positivity),pow_succ' R (i*2)]
  exact k.trans (by
    rw [show (2:ℝ)^2 = 4 by norm_num,
      mul_comm (4:ℝ) n,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right large
      (pow_nonneg rp.le _)) nn)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U : x.f.Q →* Matrix J J ℂ} {W : Matrix J I ℂ}

set_option maxRecDepth 4096 in
theorem dim (pos : 0 < x.base) (uni : ∀ g, U g ∈ unitaryGroup J ℂ) (iso : Wᴴ*W=1)
    (far : ∀ g ∈ x.balls.sets ((s.R:ℝ)^(1/8:ℝ)), g ≠ 1 → ∀ ζ : ℂ, ‖ζ‖=1 →
      √x.base/(s.R:ℝ)^90 < (U g*W-ζ • W).frobeniusNorm) :
    x.base/(s.R:ℝ)^181 ≤ Fintype.card I := by
  obtain ⟨g,hg,ng⟩ := generator pos
  apply size_of_motion (i := 90) pos.le (rad_four s) (Nat.cast_nonneg _)
  refine lt_of_lt_of_le (far g hg ng (1:ℂ) (norm_one (α := ℂ))) ?_
  rw [one_smul]
  exact motion_cap iso (uni g)

end Compression

end BabaiDiameter.LogLog.Bridge.Active
