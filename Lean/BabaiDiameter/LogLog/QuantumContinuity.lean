import BabaiDiameter.LogLog.QuantumDiagonal
import BabaiDiameter.LogLog.QuantumModulus

/-! Entropy and information vary continuously at a uniform trace norm scale. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum

open Real Matrix
open scoped ComplexOrder MatrixOrder
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z]
  {A B : Matrix ι ι ℂ} {M δ : ℝ}

theorem entropy_sub_le (ha : State A) (hb : State B)
    (density : (M • (1:Matrix ι ι ℂ) - A).PosSemidef)
    (dist : (B-A).traceNorm ≤ δ) (one : δ ≤ 1) :
    entropy B - entropy A ≤ δ * log (exp 1 * (Fintype.card ι:ℝ) * M / δ) := by
  rcases (traceNorm_nonneg _ |>.trans dist).eq_or_lt with z|p
  · have eq := sub_eq_zero.mp (traceNorm_eq_zero.mp
      (le_antisymm (dist.trans_eq z.symm) (traceNorm_nonneg _)))
    rw [eq,sub_self,← z,zero_mul]
  have da := ha.1.isHermitian.isDiagonalization
  have bound (i : ι) := observed_bounds da ha density i
  have oneB : ((1:ℝ) • (1:Matrix ι ι ℂ)-B).PosSemidef := by
    rw [one_smul]; exact Matrix.le_iff.mp hb.le_one
  have eb : entropy A = ∑ i, negMulLog (observed ha.1.isHermitian.eigenvectors A i) := by
    simp only [entropy_eq_sum da,observed_eq da]
  rw [eb]
  refine (sub_le_sub (entropy_le_observed da hb) le_rfl).trans ?_
  exact diagonal_modulus (fun i => (observed_bounds da hb oneB i).1)
    (fun i => (bound i).1) (fun i => (bound i).2) (observed_sum da hb) (observed_sum da ha)
    ((observed_distance da B A).trans dist) p one

theorem continuity (ha : State A) (hb : State B)
    (ma : (M • (1:Matrix ι ι ℂ) - A).PosSemidef)
    (mb : (M • (1:Matrix ι ι ℂ) - B).PosSemidef)
    (dist : (A-B).traceNorm ≤ δ) (one : δ ≤ 1) :
    |entropy A - entropy B| ≤ δ * log (exp 1 * (Fintype.card ι:ℝ) * M / δ) := by
  rw [abs_sub_le_iff]
  exact ⟨entropy_sub_le hb ha mb dist one,
    entropy_sub_le ha hb ma ((traceNorm_sub_comm B A).trans_le dist) one⟩

theorem entropy_continuity (ha : State A) (hb : State B)
    (dist : (A-B).traceNorm ≤ δ) (one : δ ≤ 1) :
    |entropy A - entropy B| ≤ (Fintype.card ι:ℝ) * δ * log (exp 1 / δ) := by
  have d {X : Matrix ι ι ℂ} (hx : State X) : ((1:ℝ) • (1:Matrix ι ι ℂ) - X).PosSemidef := by
    rw [one_smul]; exact Matrix.le_iff.mp hx.le_one
  have c : 1 ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp ha.card_pos)
  exact (continuity ha hb (d ha) (d hb) dist one).trans
    (coarse_modulus c ((traceNorm_nonneg _).trans dist) one)

theorem info_continuity (μ : Law Z) {F G : Z → Matrix ι ι ℂ}
    (ha : ∀ z, State (F z)) (hb : ∀ z, State (G z))
    (dist : ∀ z, (F z - G z).traceNorm ≤ δ) (one : δ ≤ 1) :
    |info μ F - info μ G| ≤ 2 * (Fintype.card ι:ℝ) * δ * log (exp 1 / δ) := by
  have mean := entropy_continuity (State.avg μ ha) (State.avg μ hb)
    ((avg_distance μ F G).trans (μ.ex_le_const dist)) one
  have terms := μ.abs_ex_le_const (fun z => entropy_continuity (ha z) (hb z) (dist z) one)
  rw [Law.ex_sub] at terms
  unfold info
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add mean terms).trans_eq (by ring))

end BabaiDiameter.LogLog.Quantum
