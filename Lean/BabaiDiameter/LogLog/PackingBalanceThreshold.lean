import BabaiDiameter.LogLog.PackingBalanceLocal
import BabaiDiameter.LogLog.PackingBalanceRatio

/-! A common cut with a small boundary strip, chosen from a discrete grid. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {I J : Type} {c h q : ℝ}

theorem disjoint_sum (p : Law I) (A : Finset J) (E : J → I → Prop)
    (disj : ∀ x ∈ A, ∀ y ∈ A, ∀ i, E x i → E y i → x = y) :
    ∑ j ∈ A, p.pr (E j) ≤ 1 := by
  rw [← Law.ex_card_filter]
  apply Law.ex_le_const
  intro i
  have h : (A.filter (fun j => E j i)).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    rw [mem_filter] at hx hy
    exact disj x hx.1 y hy.1 i hx.2 hy.2
  exact_mod_cast h

theorem threshold (p : Law I) (m : I → ℝ) (cp : 0 < c) (hp : 0 < h)
    (qp : 0 < q) (room : q * (16*h) ≤ 1) :
    ∃ t : ℝ, c ≤ t ∧ t ≤ 2*c ∧ p.pr (fun i => |m i - t| ≤ 6*h*c) ≤ 1/q := by
  let t (j : ℕ) := c + j * (16*h*c)
  let E (j : ℕ) (i : I) := |m i - t j| ≤ 6*h*c
  have step {x y : ℕ} (lt : x < y) : t x + 16*h*c ≤ t y := by
    have s : (x:ℝ) + 1 ≤ y := by exact_mod_cast lt
    unfold t
    linarith only [mul_le_mul_of_nonneg_right s (show 0 ≤ 16*h*c by positivity)]
  have disj (x y : ℕ) (i : I) (a : E x i) (b : E y i) : x = y := by
    have hx := abs_le.mp a
    have hy := abs_le.mp b
    rcases lt_trichotomy x y with lt|eq|gt
    · linarith only [hx,hy,step lt,mul_pos hp cp]
    · exact eq
    · linarith only [hx,hy,step gt,mul_pos hp cp]
  have total : ∑ j ∈ range ⌈q⌉₊, p.pr (E j) ≤ ∑ _j ∈ range ⌈q⌉₊, 1/q := by
    refine (disjoint_sum p _ E (fun x _ y _ => disj x y)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range,mul_one_div,le_div_iff₀ qp,one_mul]
    exact Nat.le_ceil _
  obtain ⟨j,hj,hit⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (Nat.ceil_pos.mpr qp).ne') total
  have jl : (j:ℝ) < q := Nat.lt_ceil.mp (mem_range.mp hj)
  refine ⟨t j,le_add_of_nonneg_right (by positivity),?_,hit⟩
  have step' := (mul_le_mul_of_nonneg_right jl.le (show 0 ≤ 16*h from by positivity)).trans room
  unfold t
  linarith only [mul_le_mul_of_nonneg_right step' cp.le]

private theorem score_ratio {x y : ℝ} (xp : 0 < x) (yp : 0 < y) (hxy : y ≤ (1+h)*x) :
    score x ≤ (1+h)^2 * score y := by
  rw [score,score,mul_one_div,div_le_div_iff₀ (pow_pos xp 2) (pow_pos yp 2),one_mul,← mul_pow]
  exact pow_le_pow_left₀ yp.le hxy 2

theorem unchanged {t x y : ℝ} (lo : c ≤ t) (hi : t ≤ 2*c) (hp : 0 ≤ h) (hs : h ≤ 1)
    (xp : 0 < x) (yp : 0 < y) (near : Near h x y) (strip : ¬ |score x - t| ≤ 6*h*c) :
    t ≤ score x ↔ t ≤ score y := by
  have bound (z : ℝ) (zp : 0 ≤ z) (zt : z ≤ t) : (1+h)^2 * z ≤ z + 6*h*c := by
    have e : (1+h)^2 ≤ 1+3*h := by linarith only [mul_le_of_le_one_right hp hs]
    have r := mul_le_mul_of_nonneg_left (zt.trans hi) hp
    linarith only [mul_le_mul_of_nonneg_right e zp,r]
  have hc : 0 ≤ c := by linarith only [lo,hi]
  have d : 0 ≤ 6*h*c := by positivity
  have a := score_ratio xp yp near.2
  have b := score_ratio yp xp near.1
  constructor
  · intro hx
    by_contra! hy
    have e := bound (score y) (by unfold score; positivity) hy.le
    exact strip (abs_le.mpr ⟨by linarith only [hx,d],by linarith only [a,e,hy]⟩)
  · intro hy
    by_contra! hx
    have e := bound (score x) (by unfold score; positivity) hx.le
    exact strip (abs_le.mpr ⟨by linarith only [b,e,hy],by linarith only [hx,d]⟩)

end BabaiDiameter.LogLog.Packing.Balance
