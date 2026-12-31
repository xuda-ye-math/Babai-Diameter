import BabaiDiameter.LogLog.WindowDrift
import BabaiDiameter.Walk.Length

/-! The tail of the principal component at the trial center. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Matrix Real
namespace Run.Selected
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m)

theorem trial_size : l2Norm (v+s.trial) ≤ 3/2 * l2Norm v := by
  have le : l2Norm s.trial ≤ middle X j * l2Norm v := s.trial_middle
  have cl := (h.middle_bounds s.cap.le).2.2
  exact (l2Norm_add_le _ _).trans
    (by linarith only [le,mul_le_mul_of_nonneg_right cl (l2Norm_nonneg v),l2Norm_nonneg v])

theorem trial_tail :
    excess s.components.main (v+s.trial) (2*h.pair i (j+1) m) ≤
      18 * exp (2*X-X^3) := by
  classical
  let f := quadratic v (h.witness (i+1)) s.trial
  let C := h.pair i (j+1) m
  have le : s.principal.pr (fun g => 2*C < f g) ≤ 2 * exp (-(X^3)) := by
    have u := capped_tail s.cap_nonneg s.principal_cap (f:=f) s.major_le s.next_positive
    rwa [cap_succ, sub_add_cancel_left] at u
  let M := 9 * exp X ^ 2
  have bound (g : G) : f g ≤ M := by
    have l : displacement (v+s.trial) (g*h.witness (i+1)*g⁻¹) ≤ 3*exp X := by
      linarith only [displacement_trivial (v+s.trial) (g*h.witness (i+1)*g⁻¹),
        s.trial_size,h.norm_le_exp]
    exact (pow_le_pow_left₀ (l2Norm_nonneg _) l 2).trans_eq (by unfold M; ring)
  change excess (signedOrbit s.principal (h.witness (i+1))) _ _ ≤ _
  rw [excess_orbit]
  have mp : 0 ≤ M := by unfold M; positivity
  apply le_trans (b := M * s.principal.pr (fun g => 2*C < f g))
  · rw [Law.pr_eq,← Law.ex_const_mul]
    exact Law.ex_mono _ fun g => positive_part_le (mul_nonneg (by norm_num) s.next_positive.le)
      mp (bound g)
  apply (mul_le_mul_of_nonneg_left le mp).trans_eq
  rw [sub_eq_add_neg,exp_add,show exp (2*X) = exp X ^ 2 by rw [two_mul,exp_add,sq]]
  unfold M
  ring

variable (small : selectionError k ≤ 1/100)
include small

theorem exception_small : 18 * exp (2*X-X^3) ≤ selectionError k * s.value := by
  have reg := h.reg
  have xp := reg.positive

  have val : exp (-3*X) / 3 ≤ s.value := by
    apply le_trans _ (s.value_lower small)
    exact div_le_div_of_nonneg_right (h.lo.trans (h.pair_bounds s.depth s.cap.le).1) (by norm_num)
  apply le_trans _ (mul_le_mul reg.inverse_le_error val (by positivity) reg.error_pos.le)
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_div one_ne_zero xp.ne',
    log_div (by positivity) (by norm_num), log_exp, log_exp, log_one]
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 18),
    log_le_self (by norm_num : (0:ℝ) ≤ 3),log_le_self xp.le,reg.large,
    mul_le_mul_of_nonneg_right (by linarith [reg.large] : 20 ≤ X) (sq_nonneg X),
    le_self_pow₀ reg.xpos (by decide : 2 ≠ 0)]

theorem main_small :
    excess s.components.main (v+s.trial) (2*h.pair i (j+1) m) ≤ selectionError k * s.value :=
  s.trial_tail.trans (s.exception_small small)

end Run.Selected
end BabaiDiameter.LogLog.Window

/-! The non-principal part of the step measure, before normalization. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Run.Selected
open Real
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m)

noncomputable def remainder (f : G → ℝ) :=
  stepWeight k X m * s.stepLaw.ex f - s.components.main.ex f

theorem remainder_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ s.remainder f :=
  sub_nonneg.mpr (s.step_component f hf).1

theorem remainder_mono {f g : G → ℝ} (le : ∀ x, f x ≤ g x) : s.remainder f ≤ s.remainder g := by
  have nn := s.remainder_nonneg (f:=fun x => g x - f x) (fun x => sub_nonneg.mpr (le x))
  simp only [remainder,Law.ex_sub] at nn ⊢
  linarith only [nn]

theorem remainder_le {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    s.remainder f ≤ stepWeight k X m * s.stepLaw.ex f :=
  sub_le_self _ (Law.ex_nonneg _ _ hf)

theorem remainder_add (f g : G → ℝ) :
    s.remainder (fun x => 2*(f x + g x)) = 2*(s.remainder f + s.remainder g) := by
  simp only [remainder,Law.ex_const_mul,Law.ex_add]
  ring

variable (small : selectionError k ≤ 1/100)
include small

theorem trial_rest :
    s.remainder (fun g => displacement (v+s.trial) g^2) ≤ 24 * selectionError k * s.value := by
  have eq : s.remainder (fun g => displacement (v+s.trial) g^2) =
      weight m * stepEnergy s.components.other (v+s.trial) + minorWeight k X * s.auxSum s.trial := by
    change stepWeight k X m * s.objective s.trial - stepEnergy s.components.main (v+s.trial) = _
    rw [s.objective_eq]
    ring
  rw [eq]
  linarith only [s.trial_remainder,
    mul_le_mul_of_nonneg_left (s.next_upper small) h.reg.error_pos.le]

theorem rest :
    s.remainder (fun g => displacement s.vector g ^ 2) ≤ 200 * selectionError k * s.value := by
  have eq : v+s.trial - s.vector = s.trial-s.center := by unfold vector; abel
  apply (s.remainder_mono (displacement_change s.vector (v+s.trial))).trans
  rw [s.remainder_add,eq]
  have le : s.remainder (fun g => displacement (s.trial-s.center) g ^ 2) ≤
      stepWeight k X m * stepEnergy s.stepLaw (s.trial-s.center) :=
    s.remainder_le (fun _ => sq_nonneg _)
  have reg := h.reg
  have high := reg.stepWeight_upper s.weight_index.le
  have nn := stepEnergy_nonneg s.stepLaw (s.trial-s.center)
  linarith only [s.trial_rest small,le,s.change small,mul_le_mul_of_nonneg_right high nn,
    mul_nonneg reg.error_pos.le s.value_nonneg]

end BabaiDiameter.LogLog.Window.Run.Selected

/-! The final walk has small energy in its tail. Any event of small probability
also has small energy under the principal conjugator law. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Run.Selected
open Real
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m)
  (small : selectionError k ≤ 1/100)
include small

theorem trial_excess :
    excess s.stepLaw (v+s.trial) (2*h.pair i (j+1) m) ≤ 25 * selectionError k * s.value := by
  let f := fun g => max (displacement (v+s.trial) g^2 - 2*h.pair i (j+1) m) 0
  have le : s.remainder f ≤ 24 * selectionError k * s.value := by
    apply le_trans _ (s.trial_rest small)
    exact s.remainder_mono fun g => max_le
      (sub_le_self _ (mul_nonneg (by norm_num) s.next_positive.le)) (sq_nonneg _)
  have main : s.components.main.ex f ≤ selectionError k * s.value := s.main_small small
  change s.stepLaw.ex f ≤ _
  apply (le_mul_of_one_le_left (s.stepLaw.ex_nonneg f (fun _ => le_max_right _ _))
    (stepWeight_min k X m)).trans
  unfold remainder at le
  linarith only [main,le]

theorem excess_bound :
    excess s.stepLaw s.vector (16*s.value) ≤ 116 * selectionError k * s.value := by
  apply le_trans (excess_change s.stepLaw s.vector (v+s.trial)
    (b:=2*h.pair i (j+1) m) (by linarith only [s.next_upper small]))
  rw [show v+s.trial - s.vector = s.trial-s.center by unfold vector; abel]
  linarith only [s.trial_excess small,s.change small]

theorem tails :
    (s.stepLaw.ex fun y => if 10*√s.value < displacement s.vector y then
      displacement s.vector y ^ 2 else 0) ≤ 232 * selectionError k * s.value :=
  (tail_energy _ _ s.value_nonneg).trans
    (by linarith only [s.excess_bound small])

theorem main_excess :
    excess s.components.main s.vector (16*s.value) ≤ 250 * selectionError k * s.value := by
  have le : excess s.components.main s.vector (16*s.value) ≤
      stepWeight k X m * excess s.stepLaw s.vector (16*s.value) :=
    (s.step_component _ (fun _ => le_max_right _ _)).1
  have reg := h.reg
  have nn : 0 ≤ excess s.stepLaw s.vector (16*s.value) :=
    s.stepLaw.ex_nonneg _ (fun _ => le_max_right _ _)
  linarith only [le,mul_le_mul_of_nonneg_right (reg.stepWeight_upper s.weight_index.le) nn,
    s.excess_bound small,mul_nonneg reg.error_pos.le s.value_nonneg]

theorem principal_event (E : G → Prop) [DecidablePred E] :
    (s.principal.ex fun g => if E g then quadratic v (h.witness (i+1)) s.center g else 0) ≤
      (250 * selectionError k + 16 * s.principal.pr E) * s.value := by
  have le := s.main_excess small
  change excess (signedOrbit s.principal (h.witness (i+1))) (v+s.center) _ ≤ _ at le
  rw [excess_orbit] at le
  have up : (s.principal.ex fun g => if E g then quadratic v (h.witness (i+1)) s.center g else 0) ≤
      (s.principal.ex fun g => max (quadratic v (h.witness (i+1)) s.center g - 16*s.value) 0) +
      16*s.value * s.principal.pr E := by
    rw [Law.pr_eq,← Law.ex_const_mul,← Law.ex_add]
    apply Law.ex_mono
    intro g
    split
    · rw [mul_one]
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    rw [mul_zero,add_zero]
    exact le_max_right _ _
  linarith only [le,up]

end BabaiDiameter.LogLog.Window.Run.Selected

namespace BabaiDiameter.LogLog.Window.Run.Selected
open Real Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m)

include s in
theorem orbit_length {ν : Law G} (hd : Dominated ν h.reference (exp (Window.cap X R (j+1))))
    {x : G} (hx : x ∈ ball A (radiusScale k X ^ 2)) :
    (signedOrbit ν x).pr (fun g => g ∉ ball A (radiusScale k X ^ 205)) ≤
      1 / radiusScale k X ^ 1000 := by
  classical
  have reg := h.reg
  have qp := h.radius_exceeds
  have len : 2 * pathBudget k X + radiusScale k X ^ 2 ≤ radiusScale k X ^ 205 := by
    apply reg.short_conjugate_length.trans
    have le : 3 ≤ radiusScale k X ^ 4 := by
      linarith only [reg.scale_large,le_self_pow₀ qp.le (by decide : 4 ≠ 0)]
    rw [show radiusScale k X ^ 205 = radiusScale k X ^ 4 * radiusScale k X ^ 201 by ring]
    exact mul_le_mul_of_nonneg_right le (by positivity)
  let D := ball A (radiusScale k X ^ 205)
  have even (g : G) : (if g⁻¹ ∉ D then (1:ℝ) else 0) = if g ∉ D then 1 else 0 := by
    have iff : g⁻¹ ∈ D ↔ g ∈ D := (wordBalls A).inv_iff
    simp only [iff]
  rw [Law.pr_eq,signedOrbit_even _ _ _ even,← Law.pr_eq]
  apply le_trans _ ((reference_tail reg h.adm (t:=X^12) hd).trans
    (reg.long_path_bound (h.usable (Nat.succ_le_succ s.cap.le)).2.1))
  exact ν.pr_mono fun _ neg hg => neg ((wordBalls A).mono len
    ((wordBalls A).conjugate reg.pathBudget_pos.le (sq_nonneg _) hg hx))

theorem step_length :
    s.stepLaw.pr (fun g => g ∉ ball A (radiusScale k X ^ 205)) ≤ 1 / radiusScale k X ^ 1000 := by
  classical
  let E := fun g => g ∉ ball A (radiusScale k X ^ 205)
  let p := 1 / radiusScale k X ^ 1000
  have hi := (h.witness_spec s.depth.le).1
  have hs := (h.witness_spec s.depth).1
  have a : s.components.main.pr E ≤ p := s.orbit_length s.principal_next hs
  have b : s.components.other.pr E ≤ p := s.orbit_length s.secondary_next hi
  have c : s.components.first.pr E ≤ p := s.orbit_length s.principal_next hi
  have d : s.components.second.pr E ≤ p := s.orbit_length s.translated_next hi
  have e : s.components.third.pr E ≤ p := s.orbit_length s.primaryVisits_cap hi
  have l : s.components.fourth.pr E ≤ p := s.orbit_length s.translatedVisits_cap hi
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (stepWeight_min k X m))
  change stepWeight k X m * s.stepLaw.pr E ≤ stepWeight k X m * p
  simp only [Law.pr_eq] at a b c d e l ⊢
  rw [s.step_ex, stepWeight,normalizer]
  linarith only [a,mul_le_mul_of_nonneg_left b (weight_pos m).le,
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add c d) e) l)
      (minorWeight_pos k X).le]

end BabaiDiameter.LogLog.Window.Run.Selected
