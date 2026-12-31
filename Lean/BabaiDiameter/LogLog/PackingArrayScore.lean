import BabaiDiameter.LogLog.PackingArrayTable
import BabaiDiameter.LogLog.PackingArrayCode

/-! Add the squared errors for one element, its tests and all its entries
before discarding any blocks. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

private theorem aggregate {A J : Type} [Fintype A] [Fintype J] {k t : ℝ}
    (ac : (Fintype.card A:ℝ) ≤ k) (nn : 0 ≤ t) (v : J → A → ℝ) (ub : ∀ i, (∑ j, v j i) ≤ t) :
    (∑ j, ∑ i, v j i) ≤ k*t := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ (fun i _ => ub i)).trans ?_
  rw [card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ac nn

variable {G I J A B : Type} [Group G] [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype A] [Fintype B] {V : BallSystem G} {U : G →* Matrix I I ℂ}
    {Y : Finset G} {x : A → G} {z : B → G} {f : G → A → B → G}
    {k d T δ r : ℝ}

namespace Bundle
variable (h : Bundle V (entries Y f) k d T δ U J)

def drift (j : J) (a : G) := (U a*h.W j-h.W j*U a).frobeniusNorm^2

def error (j : J) (a : G) := (U a*h.W j-h.ζ j a • h.W j).frobeniusNorm^2

def score (x : A → G) (z : B → G) (j : J) (y : G) :=
  ((1-h.Q j)*h.W j).frobeniusNorm^2 + h.drift j y +
    (∑ i, h.drift j (x i)) + (∑ l, h.drift j (z l)) +
    ∑ q : A × B, h.error j (f y q.1 q.2)

set_option maxRecDepth 8192 in
theorem score_sum (table : Table V T r Y x z f) (ac : (Fintype.card A:ℝ) ≤ k)
    (bc : (Fintype.card B:ℝ) ≤ k) (y : G) (hy : y ∈ Y) :
    (∑ j, h.score x z j y) ≤ (1/k^100)^2*loss k := by
  have tests (u : G) (hu : u ∈ Y ∨ u ∈ Set.range x ∨ u ∈ Set.range z) :
      (∑ j, h.drift j u) ≤ err k :=
    h.move _ (table.local_test _ hu).1 (table.local_test _ hu).2
  have n := (err_pos h.big).le
  have ab : (Fintype.card (A × B):ℝ) ≤ k*k := by
    rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul ac bc (Nat.cast_nonneg _) (PhaseRows.pos h.big).le
  simp only [score,sum_add_distrib]
  refine le_trans ?_ (pay h.big)
  rw [add_mul,add_mul,add_mul,two_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add h.leak (tests y (.inl hy)))
    (aggregate ac n (fun j i => h.drift j (x i)) (fun i => tests _ (.inr (.inl ⟨i,rfl⟩)))))
    (aggregate bc n (fun j l => h.drift j (z l)) (fun l => tests _ (.inr (.inr ⟨l,rfl⟩)))))
    (aggregate ab n (fun j (q : A × B) => h.error j (f y q.1 q.2))
      (fun q => h.approx _ (entry hy _ _)))

theorem score_bounds (x : A → G) (z : B → G) (j : J) (y : G) :
    ((1-h.Q j)*h.W j).frobeniusNorm^2 ≤ h.score x z j y ∧
    h.drift j y ≤ h.score x z j y ∧
    (∀ i, h.drift j (x i) ≤ h.score x z j y) ∧
    (∀ l, h.drift j (z l) ≤ h.score x z j y) ∧
    (∀ i l, h.error j (f y i l) ≤ h.score x z j y) := by
  have a := sq_nonneg ((1-h.Q j)*h.W j).frobeniusNorm
  have b : 0 ≤ h.drift j y := sq_nonneg _
  have c := sum_nonneg (s := univ) (f := fun i => h.drift j (x i))
    (fun _ _ => sq_nonneg _)
  have d := sum_nonneg (s := univ) (f := fun l => h.drift j (z l))
    (fun _ _ => sq_nonneg _)
  have e := sum_nonneg (s := univ) (f := fun q : A × B => h.error j (f y q.1 q.2))
    (fun _ _ => sq_nonneg _)
  unfold score
  refine ⟨by linarith only [b,c,d,e],by linarith only [a,c,d,e],?_,?_,?_⟩
  · intro i
    refine (single_le_sum (f := fun i => h.drift j (x i)) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans ?_
    linarith only [a,b,d,e]
  · intro l
    refine (single_le_sum (f := fun l => h.drift j (z l)) (fun _ _ => sq_nonneg _)
      (mem_univ l)).trans ?_
    linarith only [a,b,c,e]
  · intro i l
    refine (single_le_sum (f := fun q : A × B => h.error j (f y q.1 q.2))
      (fun _ _ => sq_nonneg _) (mem_univ (i,l))).trans ?_
    linarith only [a,b,c,d]

def good (x : A → G) (z : B → G) (j : J) (y : G) : Prop :=
  0 < (h.W j).frobeniusNorm ∧ h.score x z j y ≤ (1/k^100)^2*h.w j

theorem missed (table : Table V T r Y x z f) (ac : (Fintype.card A:ℝ) ≤ k)
    (bc : (Fintype.card B:ℝ) ≤ k) (y : G) (hy : y ∈ Y) :
    h.omitMass (fun j => h.good x z j y) ≤ loss k := by
  have kp := PhaseRows.pos h.big
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1/k^100)^2)
  apply le_trans _ (h.score_sum table ac bc y hy)
  rw [omitMass,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have nn := (sq_nonneg _).trans (h.score_bounds x z j y).1
  split
  · rw [mul_zero]; exact nn
  next no =>
    by_cases pos : 0 < (h.W j).frobeniusNorm
    · exact le_of_not_ge (fun cheap => no ⟨pos,cheap⟩)
    · have e := le_antisymm (not_lt.mp pos) (frobeniusNorm_nonneg _)
      rw [w,e,zero_pow (by decide),mul_zero]
      exact nn

end Bundle

end BabaiDiameter.LogLog.Packing.Spectral
