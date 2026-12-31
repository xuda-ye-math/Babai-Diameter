import BabaiDiameter.LogLog.PackingPrediction

/-! Positive semidefiniteness on a finite law, pullback, and a coordinate bound. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {I X : Type}

def psd [Fintype I] (Q : I → I → ℝ) :=
  ∀ c : I → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * Q i j

def form (p : Law X) (Q : X → X → ℝ) (u v : X → ℝ) :=
  p.ex (fun i => u i * p.ex (fun j => Q i j * v j))

theorem form_symm (p : Law X) {Q : X → X → ℝ} (symm : ∀ i j, Q i j = Q j i)
    (u v : X → ℝ) : form p Q u v = form p Q v u := by
  unfold form
  simp only [← Law.ex_const_mul]
  rw [Law.ex_comm p p (fun i j => u i * (Q i j * v j))]
  apply Law.ex_congr
  intro j
  apply Law.ex_congr
  intro i
  rw [symm]
  ring

variable [Fintype I] {Q : I → I → ℝ}

private theorem pull_formula (p : Law X) (f : X → I) (u : X → ℝ) (L : I → ℝ) :
    p.ex (fun x => u x * L (f x)) =
      ∑ i, p.ex (fun x => if f x = i then u x else 0) * L i := by
  simp only [← Law.ex_mul_const]
  rw [← Law.ex_sum p _ (fun i x => (if f x = i then u x else 0) * L i)]
  apply Law.ex_congr
  intro x
  simp [ite_mul]

theorem cross (p : Law X) (f : X → I) (good : psd Q) (u v : X → ℝ) :
    form p (fun x y => Q (f x) (f y)) u v + form p (fun x y => Q (f x) (f y)) v u ≤
      form p (fun x y => Q (f x) (f y)) u u + form p (fun x y => Q (f x) (f y)) v v := by
  let a (x : X) := u x - v x
  let c (i : I) := p.ex (fun x => if f x = i then a x else 0)
  have row (i : I) : p.ex (fun y => Q i (f y) * a y) = ∑ j, c j * Q i j := by
    rw [← pull_formula]
    exact p.ex_congr fun y => mul_comm _ _
  have pos : 0 ≤ form p (fun x y => Q (f x) (f y)) a a := by
    unfold form
    rw [pull_formula p f a (fun i => p.ex (fun y => Q i (f y) * a y))]
    simp only [row,mul_sum,← mul_assoc]
    exact good c
  unfold form at *
  dsimp only [a] at pos
  simp only [mul_sub,sub_mul,Law.ex_sub] at pos
  linarith only [pos]

theorem coordinate (p : Law I) (pp : ∀ i, 0 < p.mass i)
    (symm : ∀ i j, Q i j = Q j i) (diag : ∀ i, Q i i = 1) (good : psd Q) (i : I)
    (u : I → ℝ) : (p.ex (fun j => Q i j * u j))^2 ≤ form p Q u u := by
  let s := p.ex (fun j => Q i j * u j)
  let v (j : I) := if i = j then s / p.mass i else 0
  have aux (g : I → ℝ) : p.ex (fun j => v j * g j) = s * g i := by
    rw [Law.ex_eq_sum_mass]
    simp only [v,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
    rw [← mul_assoc,mul_div_cancel₀ _ (pp i).ne']
  have ev (a : I → ℝ) : form p Q v a = s * p.ex (fun j => Q i j * a j) :=
    aux (fun x => p.ex (fun j => Q x j * a j))
  have vv : form p Q v v = s * s := by
    rw [ev]
    apply congrArg (s * ·)
    rw [← mul_one s,← diag i,← aux (Q i)]
    exact p.ex_congr fun j => mul_comm _ _
  have h : form p Q u v + form p Q v u ≤ form p Q u u + form p Q v v :=
    cross p id good u v
  rw [form_symm p symm u v,vv,ev] at h
  change s^2 ≤ _
  change s*s + s*s ≤ _ + s*s at h
  linarith only [h]

end BabaiDiameter.LogLog.Packing.Balance
