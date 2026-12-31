import BabaiDiameter.LogLog.BridgeObserveTilt

/-! An entropy-adjusted quadratic test and its one-sample expectation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Observation

variable {d : ℕ}

def score (q C : ℝ) (u : E d) (X : Op d) (s : ℝ) :=
  ‖X u‖^2 - 2*q*hs2 X - C*(s-1)

def payoff (q C : ℝ) (u : E d) (X : Op d) (p r : ℝ) :=
  p*(score q C u X (log p) - r)

namespace Source
variable (S : Source d) {p q : ℝ}

def cost (q C : ℝ) (v : E d) :=
  C * (‖v‖^2/2) + 4*q*tr (S.shift v).mean

def test (q C : ℝ) (u v : E d) (X : Op d) (p r : ℝ) (z : E d) :=
  p * (score q C u (X+S.get z) (log (p * tilt v z)) - r)

theorem test_cont (q C : ℝ) (u v : E d) (X : Op d) (hp : 0 < p) (r : ℝ) :
    Continuous (S.test q C u v X p r) := by
  have cp := S.cont
  have l : Continuous (fun z => log (p * tilt v z)) :=
    Continuous.log (by unfold tilt; fun_prop) (fun z => (mul_pos hp (tilt_positive v z)).ne')
  unfold test score hs2
  fun_prop

theorem test_shift_int (q C : ℝ) (u v : E d) (X : Op d) (hp : 0 < p) (r : ℝ) :
    Integrable (fun z => S.test q C u v X p r (z+v)) (stdGaussian (E d)) := by
  let F := S.shift v
  exact ((((F.square_integrable X u).sub ((F.hs_integrable X).const_mul (2*q))).sub
    (((log_shift_int hp v).sub (integrable_const 1)).const_mul C)).sub
      (integrable_const r)).const_mul p

theorem test_shift_bound (hq : 0 < q) (C : ℝ) (u v : E d) (X : Op d) (hp : 0 < p) (r : ℝ) :
    payoff q C u (X+(S.shift v).mean) p (r+S.cost q C v) ≤
      ∫ z, S.test q C u v X p r (z+v) ∂stdGaussian (E d) := by
  let F := S.shift v
  have i := F.square_integrable X u
  have j := (F.hs_integrable X).const_mul (2*q)
  have l := (log_shift_int hp v).sub' (integrable_const 1)
  unfold test score
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  change _ ≤ ∫ z, (‖(X+F.get z) u‖^2 - 2*q*hs2 (X+F.get z) -
    C*(log (p * tilt v (z+v))-1) - r) ∂stdGaussian (E d)
  rw [integral_sub ((i.sub' j).sub' (l.const_mul _)) (integrable_const _),
    integral_sub (i.sub' j) (l.const_mul _),integral_sub i j, integral_const_mul,
    integral_const_mul,integral_sub (log_shift_int hp v) (integrable_const _),
    log_shift_eval hp, integral_const,integral_const,probReal_univ,one_smul,one_smul]
  dsimp only [score,cost,F]
  linarith only [((S.shift v).square_bounds X u).1,
    mul_le_mul_of_nonneg_left ((S.shift v).hs_expectation X) hq.le]

end Source

end Observation

end BabaiDiameter.LogLog.Bridge
