import BabaiDiameter.LogLog.PackingHitOutput
import BabaiDiameter.LogLog.PackingHitLight

/-! Pointwise transition estimates and summation over the input points. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Hit
open scoped Classical

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  (p : G →* Equiv.Perm I) (μ : Law G) {B β θ : ℝ}

set_option maxRecDepth 4096 in
theorem initial (ap : 0 < 1/B^100) (bp : 0 ≤ β) (θ : ℝ) :
    heavy p B μ ≤ (∑ q, exception p μ β θ q) + Fintype.card I * (1/(1/B^100)*β) := by
  let α := 1/B^100
  let σ := (trials I θ).map union
  calc
    _ ≤ ∑ q, (exception p μ β θ q + 1/α*β) := by
      apply Finset.sum_le_sum
      intro q _
      let f (g : G) := p g q
      let A := targets μ f α
      change μ.pr (Hot μ f α) ≤ σ.ex (fun S => μ.pr (Bad p μ β S q)) + _
      rw [hot_list]
      have c : A.card * β ≤ 1/α * β :=
        mul_le_mul_of_nonneg_right (card_targets (α := α) μ f ap) bp
      have step (S : Finset I) : μ.pr (fun g => f g ∈ A) ≤ μ.pr (Bad p μ β S q) + 1/α*β :=
        (direct bp A).trans (add_le_add le_rfl c)
      simpa only [Law.ex_const,Law.ex_add] using σ.ex_mono step
    _ = _ := by simp [Finset.sum_add_distrib,α]

variable (ν : Law G)

def error (α β θ : ℝ) := (1/α*β + 3*α/θ^3) / θ^3

set_option maxRecDepth 4096 in
private theorem point (ap : 0 < 1/B^100) (bp : 0 ≤ β) (pos : 0 < θ) (le : θ ≤ 1) (q : I) :
    ((μ.prod (ν.prod ν)).map word).pr
        (Hot ((μ.prod (ν.prod ν)).map word) (fun y => (p y)⁻¹ q) (1/B^100)) ≤
      μ.ex (fun g => (ν.prod ν).pr (fun u => ¬ light p ν (1/B^100) q g u)) +
      2 * exception p μ β θ q + error (1/B^100) β θ := by
  let ρ := μ.prod (ν.prod ν)
  let f (x : G) := (p x)⁻¹ q
  let A := targets (ρ.map word) f (1/B^100)
  rw [hot_list,Law.pr_map]
  have eq (u : G × G × G) : f (word u) ∈ A ↔ last p q u.1 u.2 ∈ A := by
    rw [last_eq]
  rw [Law.pr_congr ρ eq]
  have h := output p μ pos le bp q (ν.prod ν) (light p ν (1/B^100) q)
    (path p q) (last p q) (light_sparse p ν ap.le q) (recover p q) A
  refine h.trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right (card_targets (α := 1/B^100) (ρ.map word) f ap) bp) le_rfl)
    (pow_pos pos 3).le

set_option maxRecDepth 4096 in
theorem transition (ap : 0 < 1/B^100) (bp : 0 ≤ β) (pos : 0 < θ) (le : θ ≤ 1) :
    heavy p B ((μ.prod (ν.prod ν)).map word) ≤
      2 * heavy p B ν + 2 * (∑ q, exception p μ β θ q) +
        Fintype.card I * error (1/B^100) β θ := by
  let d (q : I) (g : G) := (ν.prod ν).pr (fun u => ¬ light p ν (1/B^100) q g u)
  have h : ∑ q, μ.ex (d q) ≤ 2 * heavy p B ν := by
    rw [← Law.ex_sum]
    exact Law.ex_le_const _ (discard p ν B)
  rw [inverse]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun q _ => point (B := B) p μ ν ap bp pos le q)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  exact add_le_add (add_le_add h le_rfl) le_rfl

end BabaiDiameter.LogLog.Packing.Hit
