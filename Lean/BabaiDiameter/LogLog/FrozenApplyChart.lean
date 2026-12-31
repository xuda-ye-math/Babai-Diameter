import BabaiDiameter.LogLog.FrozenApplyAlphabet
import BabaiDiameter.LogLog.FrozenApplyBudget
import BabaiDiameter.LogLog.Amplification

/-! The quotient model restricts to a block chart in the intrinsic words
of the soluble subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Freezing
open Vtlean.NonVN Real
open scoped Classical

variable {s : Scales} {f : Frame s} {T : Finset f.Q} {H : Subgroup f.Q}
  {S : Finset H} {R Z : ℕ} {I : Type}
variable (b : Budget s R Z) (a : Alphabet T H S) (short : T ⊆ f.V.sets (s.short*s.W^3))
include b a short

theorem Budget.project_cost {r : ℝ} (pos : 0 ≤ r) (fit : r ≤ (Z:ℝ)^600) {y : H}
    (hy : y ∈ ball S r) : y.val ∈ f.V.sets ((s.P:ℝ)^6) := by
  have low := mul_nonneg (zero_le_one.trans s.short_one) (pow_nonneg s.Wp.le 3)
  exact f.V.mono ((mul_le_mul_of_nonneg_right fit low).trans b.cost)
    (f.V.words low pos short (a.project r pos _ hy))

variable [Fintype I] [DecidableEq I] [Nonempty I] {A : f.Q → Matrix I I ℂ}

theorem Budget.chart (dim : Real.log (2*(Fintype.card I:ℝ)) ≤ 10^250*s.W)
    (m : LocalModel (f.V.sets ((s.P:ℝ)^100000)) (1/(s.P:ℝ)^10000) A)
    (gap : Gap (f.V.sets ((s.P:ℝ)^100000)) (1/2) A) :
    Blocks.Chart (wordBalls S) ((Z:ℝ)^300) Z (fun y => A y.val) ∧
    ∀ g ∈ (wordBalls S).sets ((Z:ℝ)^300*(Z:ℝ)^300), g ≠ 1 →
      (Fintype.card I:ℝ) ≤ (A g.val-1).frobeniusNorm^2 := by
  have cover (x : H) (hx : x ∈ (wordBalls S).sets ((Z:ℝ)^300*(Z:ℝ)^300)) :
      x.val ∈ f.V.sets ((s.P:ℝ)^100000) := by
    apply f.V.mono (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 100000))
    exact b.project_cost a short (r:=(Z:ℝ)^300*(Z:ℝ)^300) (by positivity)
      (by rw [← pow_add]) hx
  have hi := (b.dim Fintype.card_pos dim).trans
    ((le_self_pow₀ (show 1 ≤ R from (by decide : 1 ≤ 100).trans b.lo)
      (by decide : 4000 ≠ 0)).trans b.slow)
  obtain ⟨sep,frob⟩ := gap_half m gap
  refine ⟨⟨by exact_mod_cast b.large,by positivity,by exact_mod_cast hi,
    ⟨inferInstance,m.nonneg.trans b.error,one_ball _ _,fun _ => mem_ball_inv,
      fun x hx => m.unitary _ (cover x hx),m.identity,fun x hx => m.adjoint _ (cover x hx),
      fun x hx y hy hxy => (m.approx _ (cover x hx) _ (cover y hy) (cover (x*y) hxy)).trans
        b.error⟩,?_⟩,?_⟩
  · intro x hx ne z hz
    exact (by norm_num : (1:ℝ)/20000 ≤ 1).trans (sep x.val (cover x hx)
      (fun e => ne (Subtype.ext e)) z hz)
  · intro x hx ne
    exact frob x.val (cover x hx) (fun e => ne (Subtype.ext e))

end BabaiDiameter.LogLog.Freezing
