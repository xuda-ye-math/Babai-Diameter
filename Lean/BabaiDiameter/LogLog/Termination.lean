import BabaiDiameter.LogLog.Gauge

/-! Termination at a single fixed index, without a bound on the number of
contractions or an assumption of legality at the last state of a prefix. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog
open Real

universe u

structure Process (α : Type u) where
  read : α → Reading
  start : α
  next : α → α → ℝ → Prop
  U : ℝ
  P : ℝ

namespace Process

variable {α : Type u} (p : Process α)

/-- A prefix records the accumulated strict-step charges. -/
inductive Prefix : ℕ → α → ℝ → Prop
  | nil : Prefix 0 p.start 0
  | snoc {n x c y a} (past : Prefix n x c) (ready : (p.read x).Ready p.U p.P)
      (move : p.next x y a) : Prefix (n + 1) y (c + a)

structure Budget (g : Gauge) (M L K H : ℝ) : Prop where
  initial : (p.read p.start).r = 1
  center : (p.read p.start).δ = 0
  width : (p.read p.start).w ≤ M
  tables : ∀ x, (p.read x).level ≤ L
  moves : ∀ x y a, p.next x y a → g.Pays (p.read x) (p.read y) a
  drift : ∀ x y a, p.next x y a → (p.read y).δ ≤ (p.read x).δ + (p.read x).r * p.U
  charges : ∀ n x c, p.Prefix n x c → c ≤ K
  cap : g.F * log M + (g.J + 1) + g.price * (K + L) ≤ H
  spread : 1 ≤ p.U
  positive : 0 ≤ H
  room : 5 * exp H * p.U ≤ p.P ^ 2

namespace Budget

variable {p} {g : Gauge} {M L K H : ℝ} (B : p.Budget g M L K H)
include B

theorem telescope {n : ℕ} {x : α} {c : ℝ} (h : p.Prefix n x c) :
    g.value (p.read x) + n ≤ g.value (p.read p.start) + g.price * c := by
  induction h with
  | nil => simp
  | snoc past ready move ih =>
    push_cast
    have step := B.moves _ _ _ move
    unfold Gauge.Pays at step
    linarith only [ih,step]

theorem balance {n : ℕ} {x : α} {c : ℝ} (h : p.Prefix n x c) :
    log (p.read x).r + n ≤ H := by
  linarith only [B.telescope h, g.initial _ B.initial B.width,
    g.radius _ (B.tables x),mul_le_mul_of_nonneg_left (B.charges n x c h) g.price_pos.le,B.cap]

theorem radius {n : ℕ} {x : α} {c : ℝ} (h : p.Prefix n x c) :
    (p.read x).r ≤ exp (H - n) :=
  (log_le_iff_le_exp (p.read x).rp).mp (le_sub_iff_add_le.mpr (B.balance h))

omit B in
private theorem half (z : ℝ) : 2 * exp (z - 1) ≤ exp z := by
  have a : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  convert mul_le_mul_of_nonneg_right a (exp_nonneg (z-1)) using 1
  rw [← exp_add,add_sub_cancel]

theorem movement {n : ℕ} {x : α} {c : ℝ} (h : p.Prefix n x c) :
    (p.read x).δ + 2 * exp (H - n) * p.U ≤ 2 * exp H * p.U := by
  induction h with
  | nil => simp [B.center]
  | @snoc n x c y a past _ move ih =>
    have u : 0 ≤ p.U := zero_le_one.trans B.spread
    rw [Nat.cast_add,Nat.cast_one,← sub_sub]
    linarith only [B.drift _ _ _ move,ih,mul_le_mul_of_nonneg_right (B.radius past) u,
      mul_le_mul_of_nonneg_right (half (H-n)) u]

theorem ready {n : ℕ} {x : α} {c : ℝ} (h : p.Prefix n x c) :
    (p.read x).Ready p.U p.P := by
  have u : 0 ≤ p.U := zero_le_one.trans B.spread
  have d : (p.read x).δ ≤ 2 * exp H * p.U :=
    (le_add_of_nonneg_right (by positivity)).trans (B.movement h)
  have v : max ((p.read x).r * p.U) 1 ≤ exp H * p.U := by
    refine max_le (mul_le_mul_of_nonneg_right ((B.radius h).trans ?_) u) ?_
    · exact exp_le_exp.mpr (sub_le_self _ (Nat.cast_nonneg _))
    · exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr B.positive) B.spread
  unfold Reading.Ready
  linarith only [v,d,B.room]

theorem exists_prefix (advance : ∀ x, (p.read x).Ready p.U p.P → ∃ y a, p.next x y a)
    (n : ℕ) : ∃ x c, p.Prefix n x c := by
  induction n with
  | zero => exact ⟨_,_,.nil⟩
  | succ n ih =>
    obtain ⟨x,c,h⟩ := ih
    obtain ⟨y,a,m⟩ := advance x (B.ready h)
    exact ⟨_,_,.snoc h (B.ready h) m⟩

theorem terminates {Z : ℝ}
    (floor : ∀ x, (p.read x).Ready p.U p.P → -Z ≤ log (p.read x).r)
    (advance : ∀ x, (p.read x).Ready p.U p.P → ∃ y a, p.next x y a) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (H + Z)
  obtain ⟨x,c,h⟩ := B.exists_prefix advance n
  linarith only [hn,B.balance h,floor x (B.ready h)]

end Budget
end Process
end BabaiDiameter.LogLog
