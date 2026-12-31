import BabaiDiameter.LogLog.OrderPairsPoint

/-! Condition the uniform product law on one order of the difference. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Screen Real
open scoped Classical

variable {G : Type} [Group G]

theorem pairs (V : BallSystem G) {F K : ℝ} (eq : F = log ((V.sets 1).card:ℝ))
    (large : K^80 ≤ F) (big : 10^30 ≤ K)
    (top : log ((V.sets 2).card:ℝ) ≤ F+F/10) (thin : Thin V (K^2) (F/3))
    {t : ℕ} (tl : 2 ≤ t) (tu : (t:ℝ) ≤ K)
    (bad : exp (-(F/(10^12*t))) < orderMass V t) :
    ∃ (Λ : Type) (_ : Fintype Λ) (μ : Law Λ) (X H : Λ → G),
      (∀ i, μ.mass i = 1/(Fintype.card Λ:ℝ)) ∧
      Function.Injective (fun i => (H i,H i*(X i)⁻¹)) ∧
      (∀ i, H i ∈ V.sets 1 ∧ H i*(X i)⁻¹ ∈ V.sets 1 ∧ orderOf (X i) = t) ∧
      (∀ i z, Listed t (X i) (H i) z → z ∈ V.sets (K^2/2)) ∧
      (∀ z, μ.pr (fun i => Listed t (X i) (H i) z) ≤ exp (-(F/3))) ∧
      2*F-log (Fintype.card Λ:ℝ) ≤ F/(10^12*t) := by
  let A := table (V.sets 1) t
  obtain ⟨ne,size,loss,room⟩ := scale V eq large big tl bad
  let _ : Nonempty ↥A := ne.to_subtype
  let H (i : A) := i.val.2
  let X (i : A) := i.val.1⁻¹*H i
  have left (i : A) : H i*(X i)⁻¹ = i.val.1 := by unfold X; group
  have mem (i : A) : (i.val.1 ∈ V.sets 1 ∧ H i ∈ V.sets 1) ∧ orderOf (X i) = t :=
    mem_table.mp i.property
  have data : Sample V t X H := by
    refine ⟨?_,?_,fun i => (mem i).1.2,fun i => (mem i).2⟩
    · intro i j e
      obtain ⟨ex,eh⟩ := Prod.mk.inj e
      exact Subtype.ext (Prod.ext (by rw [← left i,← left j,ex,eh]) eh)
    · intro i
      exact V.mono (by norm_num : (1:ℝ)+1 ≤ 2)
        (V.diff zero_le_one zero_le_one (mem i).1.1 (mem i).1.2)
  have kp : 10 ≤ K := (by norm_num : (10:ℝ) ≤ 10^30).trans big
  refine ⟨↥A,inferInstance,unif ↥A,X,H,mass_unif,?_,?_,data.radius kp tu,
    data.point (by rw [Fintype.card_coe]; exact size) eq kp tu thin top room,?_⟩
  · intro i j e
    obtain ⟨eh,ey⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (by rw [← left i,← left j,ey]) eh)
  · intro i
    rw [left]
    exact ⟨(mem i).1.2,(mem i).1.1,(mem i).2⟩
  · rw [Fintype.card_coe]
    exact loss

end BabaiDiameter.LogLog.Orders
