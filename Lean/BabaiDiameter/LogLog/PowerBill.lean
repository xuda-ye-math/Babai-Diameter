import BabaiDiameter.LogLog.Rates

/-! Charge a loss to the logarithm of the number of labels. All
labels are tested in the same original representation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Rates
variable (r : Rates s) (w : World s)

def powerBill : Bill s := fun f g c =>
  ∃ p : Quantum.Position s.original w.d.M s.P (2*r.d.C),
    (p.H = f.H ∧ p.D = f.D) ∧ g.H ≤ f.H ∧ c ≤ r.A*log p.k ∧
    ∀ a, ∃ b : f.H, b.val = p.x a ∧
      ∀ u : f.H, u.val ∈ g.H → Commute (f.view.q b) (f.view.q u)

def plain : Bill s := fun _ _ c => c ≤ r.A

def bill : Bill s := fun f g c =>
  r.plain f g c ∨ r.powerBill w f g c ∨ World.certBill s f g c

theorem power_bound : (r.powerBill w).Bounded s.count (r.A*(160*(2*r.d.C)*s.W)) := by
  intro n short f g c order bills
  choose p eq inc costs central using bills
  have size := (Nat.cast_le.mpr short.le).trans w.count_P
  have low : 1 ≤ 2*r.d.C := by linarith only [r.d.one]
  have b := Quantum.ordered_supply w.large w.d.M w.d.model w.d.hi low
    (r.twoC.trans r.AP) size f g order inc p eq central
  exact (Finset.sum_le_sum fun i _ => costs i).trans (by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left b r.pos.le)

theorem plain_bound : r.plain.Bounded s.count (10^501*s.W*r.A) := by
  intro n short f g c _ bills
  have le := (Nat.cast_le.mpr short.le).trans s.count_le
  calc
    ∑ i, c i ≤ ∑ _i : Fin n, r.A := Finset.sum_le_sum fun i _ => bills i
    _ = (n:ℝ)*r.A := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right le r.pos.le

theorem fit_total :
    10^501*r.A + (r.A*(160*(2*r.d.C))+10*10^250) ≤ s.q := by
  have first := mul_le_mul_of_nonneg_right (r.big (by decide : 501 ≤ 600)) r.pos.le
  have second := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left r.twoC (by norm_num : (0:ℝ) ≤ 160)) r.pos.le
  have third : 10*10^250 ≤ r.A^2 := by
    rw [← pow_succ']
    exact (r.big (by decide)).trans (le_self_pow₀ r.one (by decide))
  refine le_trans (b := 162*r.A^2) ?_
    ((mul_le_mul_of_nonneg_right (by linarith only [r.high] : 162 ≤ r.A)
      (sq_nonneg _)).trans ?_)
  · apply (add_le_add first (add_le_add second third)).trans
    exact le_of_eq (by ring)
  rw [← pow_succ']
  exact (pow_le_pow_right₀ r.one (by decide)).trans r.huge

theorem bound : (r.bill w).Bounded s.count (s.q*s.W) := by
  intro n short f g c order bills
  have b := Bill.combine (D := fun f g c => r.powerBill w f g c ∨ World.certBill s f g c)
    r.plain_bound (Bill.combine (r.power_bound w) w.certBound)
    short f g c order bills
  exact b.trans (by
    apply le_trans _ (mul_le_mul_of_nonneg_right r.fit_total s.Wp.le)
    rw [add_mul,add_mul,mul_right_comm (10^501:ℝ) s.W r.A,← mul_assoc r.A _ s.W])

theorem small {f g : Frame s} {c : ℝ} (h : c ≤ r.A) : r.bill w f g c := Or.inl h

theorem certified {f g : Frame s} {c : ℝ} (h : World.certBill s f g c) :
    r.bill w f g c := Or.inr (Or.inr h)

end Rates
end BabaiDiameter.LogLog
