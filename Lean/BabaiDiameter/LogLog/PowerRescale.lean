import BabaiDiameter.LogLog.PowerPool

/-! Rescale the balls only after fixing the subgroup through which
the next table is projected. The same element supplies all the powers. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

open Screen

namespace Powers
variable {G : Type} [Group G] {V : BallSystem G} {a b H : ℝ} {k : ℕ}

theorem word {x : G} (ha : 0 ≤ a) (hx : x ∈ V.sets a) (i : ℕ) :
    x^i ∈ V.sets ((i:ℝ)*a) := by
  induction i with
  | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul] using V.one (le_refl 0)
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact V.mul (by positivity) ha ih hx

variable {r : Rates s}

theorem rescale (w : World s) {f g : Frame s} (sub : g.H ≤ f.H)
    (B : BallSystem f.Q) (ha : 0 ≤ a) (fit : (height k)^6*(10*k*a) ≤ b)
    (short : B.sets b ⊆ f.V.sets ((s.P:ℝ)^100))
    (base : H ≤ log ((B.sets a).card:ℝ))
    (top : log ((B.sets b).card:ℝ) ≤ H + H/1000)
    (thin : Thin B b (H/(r.d.K*height k)))
    (large : r.d.K*(height k)^2 ≤ H)
    (h : Size r k) (x : f.Q) (hx : x ∈ B.sets a) (ord : k ≤ orderOf x)
    (comm : ∀ u : f.H, u.val ∈ g.H → Commute x (f.view.q u))
    {c : ℝ} (cost : c ≤ r.A*log k) : r.powerBill w f g c := by
  have kp : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.le_trans (by decide) h.low)
  have rp : 2 ≤ (height k)^6 :=
    (by linarith only [h.wp] : 2 ≤ height k).trans
      (le_self_pow₀ (by linarith only [h.wp]) (by decide))
  let V := B.dilate (by positivity : 0 ≤ 10*k*a)

  have lo : H ≤ log ((V.sets (1/10)).card:ℝ) := by
    apply base.trans
    exact volume_mono B ha (show a ≤ 1/10*(10*k*a) by
      rw [← mul_assoc,← mul_assoc,show (1:ℝ)/10*10 = 1 by norm_num,one_mul]
      exact le_mul_of_one_le_left ha kp)
  let F := log ((V.sets 1).card:ℝ)
  have le : H ≤ F := lo.trans (volume_mono V (by norm_num) (by norm_num))
  have outer : log ((V.sets ((height k)^6)).card:ℝ) ≤ F+F/1000 :=
    (volume_mono B (by positivity) fit).trans
      (top.trans (add_le_add le (div_le_div_of_nonneg_right le (by norm_num))))
  obtain ⟨choice⟩ := r.d.choose h.kw (large.trans le)
    (V:=V) (H:=F) rfl le_rfl outer
  have small : Thin V ((height k)^6) (H/(r.d.K*height k)) :=
    thin.mono (by positivity) fit le_rfl
  have p : 0 ≤ r.d.K*height k :=
    mul_nonneg (by linarith only [r.d.large]) (by linarith only [h.wp])
  refine labels w sub V choice ((B.mono fit).trans short)
    (small.mono (by positivity) le_rfl (div_le_div_of_nonneg_right le p))
    h (fun i => x^i.val) ?_ ?_
    (h.pool large lo (small.mono (by norm_num) rp le_rfl))
    (fun i u hu => (comm u hu).pow_left _) cost
  · intro i j eq
    exact Fin.ext (pow_injOn_Iio_orderOf
      (i.isLt.trans_le ord) (j.isLt.trans_le ord) eq)
  · intro i
    apply B.mono _ (word ha hx i.val)
    rw [← mul_assoc,← mul_assoc,show (1:ℝ)/10*10 = 1 by norm_num,one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) ha

end Powers
end BabaiDiameter.LogLog
