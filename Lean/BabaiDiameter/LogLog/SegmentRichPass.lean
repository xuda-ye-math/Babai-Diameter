import BabaiDiameter.LogLog.Segment

/-! Count the exceptional conjugators by two short centralizers.
One bounds the number of images and the other bounds each fiber. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Finset
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Rich

variable {s : Scales} {x : Stage s}

open Screen

theorem conjugators {G : Type} [Group G] (V : BallSystem G) {r R : ℝ}
    (rp : 0 ≤ r) (le : 2+r ≤ R)
    (large : 100 ≤ log ((V.sets 1).card:ℝ))
    (thin : Thin V R (log ((V.sets 1).card:ℝ)/10))
    (a : G) (ha : a ∈ V.sets r) (na : a ≠ 1)
    (b : G) (hb : b ∈ V.sets r) (nb : b ≠ 1) :
    9/10 ≤ (unifOn (V.sets 1) ⟨1,V.one zero_le_one⟩).pr
      (fun g => ⁅g*a*g⁻¹,b⁆ ≠ 1) := by
  let A := V.sets 1
  let f (g : G) := g*a*g⁻¹
  let D := A.filter (fun g => ⁅f g,b⁆ = 1)
  let C (y : G) := (V.sets R).filter (fun g => Commute g y)
  have inc : D.image f ⊆ C b := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    obtain ⟨h,e⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨V.mono (by linarith only [le] : 2*1+r ≤ R)
      (V.conjugate zero_le_one rp h ha),commutatorElement_eq_one_iff_mul_comm.mp e⟩
  have fiber (y : G) (hy : y ∈ D.image f) :
      (D.filter (fun g => f g = y)).card ≤ (C a).card := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    apply card_le_card_of_injOn (fun h => g⁻¹*h) _ (fun _ _ _ _ e => mul_left_cancel e)
    intro h hh
    obtain ⟨hd,e⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨V.mono (by linarith only [rp,le] : 1+1 ≤ R)
      (V.diff zero_le_one zero_le_one (mem_filter.mp hg).1 (mem_filter.mp hd).1),
      OneNear.difference e.symm⟩
  have card : D.card ≤ (C b).card*(C a).card := by
    have maps : Set.MapsTo f (D:Set G) (D.image f:Set G) := fun _ h => mem_image_of_mem f h
    rw [card_eq_sum_card_fiberwise maps]
    apply le_trans (sum_le_sum fiber)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card inc)
  have cp (y : G) : 0 < ((C y).card:ℝ) := center_pos V (by linarith only [le,rp]) y
  have ap : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (V.positive zero_le_one)
  have ra : r ≤ R := by linarith only [le]
  have pa := cp a
  have pb := cp b
  have count : 10*((C b).card:ℝ)*(C a).card ≤ A.card := by
    rw [← log_le_log_iff (by positivity) ap,log_mul (by positivity) (cp a).ne',
      log_mul (by norm_num) (cp b).ne']
    have ca : log ((C a).card:ℝ) ≤ log (A.card:ℝ)/10 := thin a (V.mono ra ha) na
    have cb : log ((C b).card:ℝ) ≤ log (A.card:ℝ)/10 := thin b (V.mono ra hb) nb
    change 100 ≤ log (A.card:ℝ) at large
    linarith only [ca,cb,large,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have frac : (D.card:ℝ)/A.card ≤ 1/10 := by
    rw [div_le_iff₀ ap]
    have c : (D.card:ℝ) ≤ (C b).card*(C a).card := by exact_mod_cast card
    linarith only [c,count]
  have ne : A.Nonempty := ⟨1,V.one zero_le_one⟩
  change 9/10 ≤ (unifOn A ne).pr (fun g => ¬⁅f g,b⁆ = 1)
  rw [Law.pr_not,pr_unifOn]
  change 9/10 ≤ 1-(D.card:ℝ)/A.card
  linarith only [frac]

theorem base (a : Segment x) : 100 ≤ x.base := by
  apply le_trans _ a.big
  have le : s.W ≤ s.W^s.q := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le s.W1 s.q1
  unfold Scales.bStar
  linarith only [mul_le_mul_of_nonneg_left le (log_pos (by norm_num : (1:ℝ) < 2)).le,
    mul_le_mul_of_nonneg_right log_two_gt_d9.le s.Wp.le,s.W_large]

end Rich
end BabaiDiameter.LogLog.Bridge.Segment
