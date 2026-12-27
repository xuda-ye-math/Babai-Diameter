import BabaiDiameter.Motion.Simultaneous
import BabaiDiameter.Models.Separation

/-! Domain and error margins needed by one contraction. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix Real
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {ε t s : ℝ} {n : ℕ} {V : BallSystem G}

structure Budget (V : BallSystem G) (n : ℕ) (t : ℝ) (Ω : Finset G)
    (ε : ℝ) (M : G → Matrix I I ℂ) : Prop where
  large : (10:ℝ)^104 ≤ n
  pos : 0 ≤ t
  domain : V.sets (100*n^2*t) ⊆ Ω
  model : LocalModel Ω ε M
  sep : Separated Ω (1/20000) M
  fine : ε ≤ 1/10^51
  precise : 100*n^2*ε*√(Fintype.card I) ≤ 1/10^9
  sim : Simultaneous V n t

namespace Budget
variable (b : Budget V n t Ω ε M)
include b

theorem np : (0:ℝ) < n := lt_of_lt_of_le (by norm_num) b.large

theorem strong : 2 ≤ (n:ℝ)^2 := by nlinarith only [b.large]

theorem lower : 12*t ≤ 4*n^2*t :=
  mul_le_mul_of_nonneg_right (by nlinarith only [b.large]) b.pos

theorem room : V.sets (4*n^2*t) ⊆ Ω :=
  (V.mono (by gcongr <;> first | exact b.pos | norm_num : 4*(n:ℝ)^2*t ≤ 100*n^2*t)).trans b.domain

theorem twelve : V.sets (12*t) ⊆ Ω := (V.mono b.lower).trans b.room

theorem sub : V.sets t ⊆ Ω := (V.mono (by linarith only [b.pos] : t ≤ 12*t)).trans b.twelve

theorem floor {w : G} (hw : w ∈ V.sets t) (nw : w ≠ 1) :
    1/20000 ≤ (M w-1).frobeniusNorm := by
  have le := b.sep _ (b.sub hw) nw 1 norm_one
  rw [one_smul] at le
  exact le.trans (opNorm_le_frobeniusNorm _)

theorem margin (lo : 1/20000 ≤ s) :
    (11*ε+4*(4*n^2*ε))*√(Fintype.card I) ≤ s/4 := by
  have a := mul_le_mul_of_nonneg_right b.strong
    (mul_nonneg b.model.nonneg (sqrt_nonneg (Fintype.card I)))
  linarith only [a,b.precise,lo]

theorem first (lo : 1/20000 ≤ s) :
    3*ε*√(Fintype.card I) ≤ s := by
  have a := mul_le_mul_of_nonneg_right b.strong
    (mul_nonneg b.model.nonneg (sqrt_nonneg (Fintype.card I)))
  linarith only [a,b.precise,lo]

end Budget
end BabaiDiameter.Motion
