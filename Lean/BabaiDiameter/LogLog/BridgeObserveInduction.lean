import BabaiDiameter.LogLog.BridgeObserveTerminal

/-! Integrating one independent observation at a time replaces the full product density. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Observation

namespace Source
variable {d : ℕ} {ι : Type} [Fintype ι] {μ : Law ι} {b : ι → E d} {q : ℝ}

variable (S : Source d) (B : Op d)

def accumulated (v : E d) (X : Op d) (k : ℕ) :=
  X + (k:ℝ) • ((S.shift v).mean-B)

theorem payoff_update (hq : 0 < q) (C : ℝ) (u v : E d)
    (X : Op d) (k : ℕ) {p : ℝ} (hp : 0 < p) :
    let r := S.cost q C v
    let f := fun z => payoff q C u (S.accumulated B v (X+S.get z-B) k)
      (p * tilt v z) (k*r)
    Integrable f (stdGaussian (E d)) ∧
      payoff q C u (S.accumulated B v X (k+1)) p (((k+1:ℕ):ℝ)*r) ≤
        ∫ z, f z ∂stdGaussian (E d) := by
  let Z := X-B + (k:ℝ) • ((S.shift v).mean-B)
  have e (z : E d) : S.accumulated B v (X+S.get z-B) k = Z + S.get z := by
    unfold accumulated Z
    abel
  have m : S.accumulated B v X (k+1) = Z + (S.shift v).mean := by
    unfold accumulated Z
    apply ContinuousLinearMap.ext
    intro x
    simp only [Nat.cast_succ,add_apply,sub_apply,smul_apply,add_smul,one_smul]
    abel
  simp only [e, m, Nat.cast_succ, add_mul, one_mul]
  exact S.payoff_step hq C u v Z hp (k*S.cost q C v)

theorem induction_bound (small : ‖B‖ ≤ 2) (v : ι → E d) (h : Proxy μ b q) (qp : 0 < q)
    {n : ℝ} (np : 0 < n) (k : ℕ) (X : Op d) (space : ‖X‖ + 4*k ≤ 4*n)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    μ.ex (fun i => payoff q (penalty q n) (b i) (S.accumulated B (v i) X k) (p i)
      (k*S.cost q (penalty q n) (v i))) ≤ penalty q n := by
  induction k generalizing p X with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero] at space
    have acc0 (w : E d) : S.accumulated B w X 0 = X := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [accumulated,Nat.cast_zero,add_apply,smul_apply,zero_smul,add_zero]
    simp only [acc0,Nat.cast_zero,zero_mul]
    exact terminal h qp np X space p hp
  | succ k ih =>
    apply average_step μ _
      (fun i z => payoff q (penalty q n) (b i)
        (S.accumulated B (v i) (X+S.get z-B) k) (p i * tilt (v i) z)
        (k*S.cost q (penalty q n) (v i))) _
      (fun i => S.payoff_update B qp _ (b i) (v i) X k (hp i))
    intro z
    apply ih _ _ _ (fun i => mul_pos (hp i) (tilt_positive (v i) z))
    rw [Nat.cast_succ] at space
    linarith only [space, S.bound z,small,norm_sub_le (X+S.get z) B,norm_add_le X (S.get z)]

end Source

end Observation

end BabaiDiameter.LogLog.Bridge
