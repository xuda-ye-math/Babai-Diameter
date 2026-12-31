import BabaiDiameter.LogLog.PackingArrayScore

/-! Normalize the positive compressions on the good blocks before applying the phase estimate. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

variable {G I J A B : Type} [Group G] [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype A] [Fintype B] {V : BallSystem G} {U : G →* Matrix I I ℂ}
    {Y : Finset G} {x : A → G} {z : B → G} {f : G → A → B → G}
    {k d T δ r : ℝ}

namespace Bundle
variable (h : Bundle V (entries Y f) k d T δ U J)

def normalized (j : J) : Matrix I I ℂ := (((h.W j).frobeniusNorm⁻¹ : ℝ) : ℂ) • h.W j

theorem normalized_psd (j : J) : (h.normalized j).PosSemidef :=
  (h.psd j).smul (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (frobeniusNorm_nonneg _),rfl⟩)

theorem normalized_unit (j : J) (hp : 0 < (h.W j).frobeniusNorm) :
    (h.normalized j).frobeniusNorm = 1 := by
  rw [normalized,frobeniusNorm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hp.ne']

variable {h} {j : J} {y : G}

private theorem normalize (ok : h.good x z j y) {L : Matrix I I ℂ}
    (cheap : L.frobeniusNorm^2 ≤ h.score x z j y) :
    ((((h.W j).frobeniusNorm⁻¹:ℝ):ℂ) • L).frobeniusNorm ≤ 1/k^100 := by
  have kp := PhaseRows.pos h.big
  have hp := ok.1
  rw [frobeniusNorm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hp,mul_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact cheap.trans ok.2

theorem good.leak (ok : h.good x z j y) :
    ((1-h.Q j)*h.normalized j).frobeniusNorm ≤ 1/k^100 := by
  rw [normalized,Matrix.mul_smul]
  exact normalize ok (h.score_bounds x z j y).1

set_option maxRecDepth 2048 in
theorem good.rank (ok : h.good x z j y) : 0 < (h.Q j).rank := by
  by_contra! bad
  have e := ok.leak
  rw [rank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bad),sub_zero,Matrix.one_mul,
    h.normalized_unit j ok.1] at e
  have p : 1 < k^100 :=
    (show 1 < k by linarith only [PhaseRows.huge h.big]).trans_le
      (le_self_pow₀ (PhaseRows.base h.big) (by decide))
  exact ((div_lt_one (zero_lt_one.trans p)).mpr p).not_ge e

theorem good.move (ok : h.good x z j y) (u : G)
    (hu : u = y ∨ u ∈ Set.range x ∨ u ∈ Set.range z) :
    (U u*h.normalized j-h.normalized j*U u).frobeniusNorm ≤ 1/k^100 := by
  rw [normalized,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  apply normalize ok
  obtain ⟨_,a,b,c,_⟩ := h.score_bounds x z j y
  rcases hu with rfl|⟨i,rfl⟩|⟨l,rfl⟩
  · exact a
  · exact b i
  exact c l

theorem good.phase (ok : h.good x z j y) (i : A) (l : B) :
    (U (f y i l)*h.normalized j-h.ζ j (f y i l) • h.normalized j).frobeniusNorm ≤
      1/k^100 := by
  rw [normalized,Matrix.mul_smul,smul_comm (h.ζ _ _),← smul_sub]
  exact normalize ok ((h.score_bounds x z j y).2.2.2.2 i l)

end Bundle

end BabaiDiameter.LogLog.Packing.Spectral
