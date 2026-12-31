import BabaiDiameter.LogLog.SegmentLossRank
import BabaiDiameter.LogLog.PowerRange

/-! Repeating the segment action for the common order tests. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Segment
open Real Matrix
open scoped ComplexOrder MatrixOrder

private theorem repeat_budget {R v : ℝ} {N : ℕ} (rp : 0 < R) (big : 1000 ≤ v)
    (lo : v ≤ log R) (hi : log R ≤ 2*v^2) (count : v^5 ≤ (N:ℝ)) :
    log (R^201)/(N:ℝ) + 1/R^148*log (2*R^201/(1/R^148)) ≤ 1/v := by
  have v1 : 1 ≤ v := by linarith only [big]
  have vp := zero_lt_one.trans_le v1
  have lin := log_le_sub_one_of_pos rp
  have vr : v ≤ R := by linarith only [lo,lin]
  have r1 := v1.trans vr
  have np := (pow_pos vp 5).trans_le count
  have first : log (R^201)/(N:ℝ) ≤ 1/v/2 := by
    rw [log_pow,Nat.cast_ofNat,div_div,div_le_div_iff₀ np (by positivity),one_mul]
    apply le_trans _ ((pow_le_pow_right₀ v1 (by decide : 4 ≤ 5)).trans count)
    have c : 804 ≤ v := by linarith only [big]
    linarith only [mul_le_mul_of_nonneg_right hi vp.le,
      mul_le_mul_of_nonneg_right c (pow_pos vp 3).le]
  have aux : log (2*R^201/(1/R^148)) ≤ 350*R := by
    rw [log_div (by positivity) (by positivity),log_div (by norm_num) (by positivity),
      log_one,log_mul (by norm_num) (by positivity),log_pow,log_pow,
      Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [log_two_lt_d9,lin,rp]
  have second : 1/R^148*log (2*R^201/(1/R^148)) ≤ 1/v/2 := by
    rw [one_div,inv_mul_eq_div,div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans _ (pow_le_pow_right₀ r1 (by decide : 3 ≤ 148))
    rw [one_div] at aux
    have c : 700 ≤ R := by linarith only [big,vr]
    linarith only [mul_le_mul_of_nonneg_right aux vp.le,
      mul_le_mul_of_nonneg_right vr rp.le,mul_le_mul_of_nonneg_right c (sq_nonneg R)]
  exact (add_le_add first second).trans_eq (add_halves _)

private theorem repeat_radius {v u K : ℝ} (big : 1000 ≤ v) (up : 0 < u) (ks : K^2 ≤ v) :
    (2*(⌈v^5⌉₊:ℝ)+1)*K^2*(4*u) ≤ v^100*u := by
  have v1 : 1 ≤ v := by linarith only [big]
  have vp := zero_lt_one.trans_le v1
  have bound : 2*(⌈v^5⌉₊:ℝ)+1 ≤ 5*v^5 := by
    linarith only [Nat.ceil_lt_add_one (pow_nonneg vp.le 5),one_le_pow₀ (n:=5) v1]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ up.le
  apply le_trans _ (pow_le_pow_right₀ v1 (by decide : 7 ≤ 100))
  have c : 20 ≤ v := by linarith only [big]
  linarith only [mul_le_mul bound ks (sq_nonneg K) (by positivity),
    mul_le_mul_of_nonneg_right c (pow_nonneg vp.le 6)]

theorem repeat_order {s : Scales} {x : Stage s} (a : Segment x) (w : World s)
    {r : Rates s} {g u : ℝ} {k : ℕ} (p : Powers.Ticket r x.base g (s.q*s.ℓ) k)
    (up : 0 < u) (room : (s.q*s.ℓ)^100*u ≤ (s.R:ℝ)^(0.041:ℝ))
    (σ : Matrix a.J a.J ℂ) (state : Quantum.State σ) (supp : a.W*a.Wᴴ*σ = σ)
    (cost : x.base*σ.opNorm ≤ (s.R:ℝ)^201)
    (leak : ∀ z ∈ x.balls.sets s.R,
      ((1-a.W*a.Wᴴ)*a.U z*CFC.sqrt σ).frobeniusNorm ≤ 1/(s.R:ℝ)^148)
    (coef : ∀ z ∈ x.balls.sets ((s.R:ℝ)^(0.05:ℝ)), z ≠ 1 →
      ‖(σ*a.U z).trace‖ ≤ 1/(k:ℝ)^50) :
    Orders.Available (x.balls.dilate (by positivity : 0 ≤ 4*u)) k x.base := by
  let v := s.q*s.ℓ
  let N := ⌈v^5⌉₊
  have big : 1000 ≤ v := (by linarith only [s.large] : 1000 ≤ s.q).trans
    (le_mul_of_one_le_right s.qp.le s.ℓ1)
  have vp : 0 < v := mul_pos s.qp s.ℓp
  have cap (n : ℕ) (h : n ≤ 10000) : (k:ℝ)^n ≤ v :=
    (pow_le_pow_right₀ p.one h).trans p.room
  have lo : v ≤ s.J := (mul_le_mul_of_nonneg_right
    (le_self_pow₀ s.q1 (by decide : 2 ≠ 0)) s.ℓp.le).trans s.Jlo
  have hi : s.J ≤ 2*v^2 := by
    unfold v
    rw [mul_pow]
    apply s.Jhi.trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_self_pow₀ s.ℓ1 (by decide)) (sq_nonneg _)) (by norm_num)
  have small : (Fintype.card a.I:ℝ)*(k:ℝ)^700 ≤ x.base := by
    apply le_trans _ (Loss.reserve a w)
    exact mul_le_mul (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_pow₀ (by norm_num))) (cap _ (by decide)) (pow_nonneg p.pos.le _) (by positivity)
  have density : (Fintype.card a.I:ℝ)*σ.opNorm ≤ (s.R:ℝ)^201 :=
    (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_pow₀ p.one)).trans small) (opNorm_nonneg _)).trans cost
  have rp := s.Rp
  have es : 1/(s.R:ℝ)^148 ≤ 1/(k:ℝ)^900 := by
    apply div_le_div_of_nonneg_left zero_le_one (pow_pos p.pos _)
    have jr : s.J ≤ s.R := (log_le_sub_one_of_pos rp).trans (sub_le_self _ zero_le_one)
    exact (cap _ (by decide)).trans (lo.trans (jr.trans (le_self_pow₀ s.R1 (by decide))))
  have budget := (repeat_budget (N:=N) rp big lo hi (Nat.le_ceil _)).trans
    (div_le_div_of_nonneg_left zero_le_one (pow_pos p.pos _) (cap 810 (by decide)))
  have short : (2*(N:ℝ)+1)*(k:ℝ)^2*(4*u) ≤ (s.R:ℝ)^(0.05:ℝ) :=
    ((repeat_radius big up (cap _ (by decide))).trans room).trans
      (rpow_le_rpow_of_exponent_le s.R1 (by norm_num))
  have full : (s.R:ℝ)^(0.05:ℝ) ≤ s.R :=
    (rpow_le_rpow_of_exponent_le s.R1 (by norm_num : (0.05:ℝ) ≤ 1)).trans_eq (rpow_one _)
  obtain ⟨proj,rank⟩ := Transfer.projection a.W a.iso
  have dp : 1 ≤ (Fintype.card a.I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=a.I)
  exact Orders.repeated (J:=N) (L:=(s.R:ℝ)^201) (ε:=1/(s.R:ℝ)^148)
    (x.balls.dilate (by positivity : 0 ≤ 4*u)) a.U a.uni _ σ proj state supp (Nat.cast_le.mpr rank.le) dp
    p.big (one_le_pow₀ s.R1) density small (Nat.ceil_pos.mpr (pow_pos vp 5))
    (by positivity) es budget (fun z hz => leak z (x.balls.mono (short.trans full) hz))
    (fun z hz => coef z (x.balls.mono short hz))

end BabaiDiameter.LogLog.Bridge.Segment
