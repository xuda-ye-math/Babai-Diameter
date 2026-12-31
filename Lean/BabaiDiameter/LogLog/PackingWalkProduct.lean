import BabaiDiameter.LogLog.PackingWalkCommutator

/-! Repeated conjugation restores movement while passing to successive derived groups. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

variable {G : Type} [Group G]

/-- A product of independent conjugates of the same element. -/
def copies (μ : Law G) (s : G) : ℕ → Law G
  | 0 => Law.pure 1
  | k+1 => (copies μ s k).bind fun x => μ.map fun g => twist s g*x

def promote (μ : Law G) (s : G) : Law G :=
  μ.bind fun g => copies μ ⁅s,twist s g⁆ 10

def rounds (μ : Law G) : ℕ → Law G
  | 0 => μ
  | i+1 => (rounds μ i).bind (promote μ)

omit [Group G] in
private theorem bind_lower (μ : Law G) (f : G → Law G) {E F : G → Prop} {p : ℝ}
    (h : ∀ x, E x → p ≤ (f x).pr F) :
    μ.pr E * p ≤ (μ.bind f).pr F := by
  rw [Law.pr_bind,Law.pr_eq,← Law.ex_mul_const]
  apply Law.ex_mono
  intro x
  split_ifs with hx
  · rw [one_mul]
    exact h x hx
  · rw [zero_mul]
    exact Law.pr_nonneg _ _

namespace Mixing
variable [Finite G] {Y : Type} [Fintype Y] [Nonempty Y] [MulAction G Y]
  {B : ℝ} {μ : Law G} (mix : Mixing B μ) (bp : 1000 ≤ B)
  (size : (Fintype.card Y:ℝ) ≤ B^3) (r : Rich G Y)
include mix bp size r

private theorem initial : 1/2 ≤ μ.pr (fun g => fixedRatio Y g ≤ 1/10) := by
  apply often μ (f := fixedRatio Y) (fun _ => Law.pr_nonneg _ _) (by norm_num)
  unfold fixedRatio
  rw [ex_pr_swap]
  apply Law.ex_le_const
  intro a
  apply (mix.point bp size a (fun y => y = a)).trans
  rw [pr_unif_comp (r.orbit a) (fun y => y = a),pr_unif_eq]
  have large : (100:ℝ) ≤ Fintype.card Y := by exact_mod_cast r.large
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100) large]

private theorem improve {s : G} (good : fixedRatio Y s ≤ 1/2) (x : G) :
    μ.ex (fun g => fixedRatio Y (twist s g*x)) ≤ (3/5)*fixedRatio Y x+11/1000 := by
  unfold fixedRatio
  rw [ex_pr_swap]
  apply le_trans (b := (unif Y).ex fun a => if x • a = a then 611/1000 else 11/1000)
  · apply Law.ex_mono
    intro a
    simp only [mul_smul]
    apply (mix.conjugate_point bp size s (x • a) a).trans
    split_ifs with h
    · rw [h,r.fixed]
      linarith only [good]
    · linarith only [r.other s (Ne.symm h)]
  · rw [Law.ex_ite]
    exact le_of_eq (by ring)

private theorem expected {s : G} (good : fixedRatio Y s ≤ 1/2) (k : ℕ) :
    (copies μ s k).ex (fixedRatio Y) ≤ (3/5)^k+3/100 := by
  induction k with
  | zero =>
    rw [copies,Law.ex_pure,pow_zero]
    exact (Law.pr_le_one _ _).trans (by norm_num)
  | succ k ih =>
    rw [copies,Law.ex_bind]
    simp only [Law.ex_map]
    apply ((copies μ s k).ex_mono (mix.improve bp size r good)).trans
    rw [Law.ex_add,Law.ex_const_mul,Law.ex_const,pow_succ]
    linarith only [ih]

private theorem amplify {s : G} (good : fixedRatio Y s ≤ 1/2) :
    1/2 ≤ (copies μ s 10).pr (fun g => fixedRatio Y g ≤ 1/10) := by
  apply often _ (f := fixedRatio Y) (fun _ => Law.pr_nonneg _ _) (by norm_num)
  exact (mix.expected bp size r good 10).trans (by norm_num)

private theorem next {s : G} (good : fixedRatio Y s ≤ 1/10) :
    1/4 ≤ (promote μ s).pr (fun g => fixedRatio Y g ≤ 1/10) := by
  unfold promote
  refine le_trans ?_ (bind_lower μ _ (E := fun g => fixedRatio Y ⁅s,twist s g⁆ ≤ 1/2)
    (fun _ h => mix.amplify bp size r h))
  linarith only [mix.commutator bp size r good]

theorem success (t : ℕ) : 1/(2*4^t) ≤ (rounds μ t).pr (fun g => fixedRatio Y g ≤ 1/10) := by
  induction t with
  | zero => simpa only [rounds,pow_zero,mul_one] using mix.initial bp size r
  | succ t ih =>
    rw [rounds]
    refine le_trans ?_ (bind_lower _ _ (E := fun g => fixedRatio Y g ≤ 1/10)
      (fun _ h => mix.next bp size r h))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/4))
    rw [pow_succ,← mul_assoc,one_div,one_div,one_div,mul_inv]

end Mixing

end BabaiDiameter.LogLog.Packing
