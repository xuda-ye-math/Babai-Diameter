import BabaiDiameter.LogLog.PackingBalanceRows

/-! Pullback of a positive kernel to a coupling controls changes in the scaling factors. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {X I : Type} [Fintype I] {ν : Law X} {Q : I → I → ℝ} {p : Law I}
  {b : I → ℝ} {h δ : ℝ} {f g : X → I} {R : X → Prop}

private theorem average_bound (a : Balanced p Q b) (good : psd Q)
    (left : ν.map f = p) (right : ν.map g = p)
    (rel : Rel (fun i j => Q (f i) (f j)) (fun i j => Q (g i) (g j)) R δ)
    (dp : 0 ≤ δ) :
    ν.ex (fun i => row ν (fun i j => Q (f i) (f j)) R i (fun i => b (f i)) (fun i => b (g i)) +
      row ν (fun i j => Q (f i) (f j)) R i (fun i => b (g i)) (fun i => b (f i))) ≤ 1+(1+δ) := by
  have u := masked (a.pull ν f left) R
  have v := compare_form rel dp (a.pull ν g right)
  rw [Law.ex_add]
  exact (cross ν f good (mask R (fun i => b (f i))) (mask R (fun i => b (g i)))).trans
    (add_le_add (u.trans (ν.pr_le_one _)) v)

theorem stability (a : Balanced p Q b) (good : psd Q)
    (left : ν.map f = p) (right : ν.map g = p)
    (rel : Rel (fun i j => Q (f i) (f j)) (fun i j => Q (g i) (g j)) R δ)
    (rel' : Rel (fun i j => Q (g i) (g j)) (fun i j => Q (f i) (f j)) R δ)
    (bad : ν.pr (fun i => ¬ R i) ≤ δ)
    (dp : 0 ≤ δ) (ds : δ ≤ 1) (hp : 0 ≤ h) (hs : h ≤ 1) :
    h^2 * ν.pr (fun i => ¬ (R i ∧ Near h (b (f i)) (b (g i)))) ≤ 26*δ := by
  have av := average_bound a good left right rel dp
  have main := ν.ex_mono (point_bound (a.pull ν f left) (a.pull ν g right) rel' dp hp hs)
  rw [Law.ex_add,Law.ex_const,Law.ex_const_mul,Law.ex_add,Law.ex_add,
    Law.ex_const_mul,Law.ex_const_mul,Law.ex_add,Law.ex_add,spill_mean (a.pull ν f left),
    spill_mean (a.pull ν g right),Law.ex_const_mul] at main
  rw [Law.ex_add] at av
  have e := mul_le_mul_of_nonneg_left av (add_nonneg zero_le_one dp)
  simp only [Law.pr_eq] at bad main ⊢
  linarith only [main,e,bad,mul_le_of_le_one_right dp ds]

end BabaiDiameter.LogLog.Packing.Balance
