import BabaiDiameter.LogLog.BridgeContractCost

/-! A common half-mass restriction for a family of vector errors. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Contract
variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem common_mass (μ : Law ι) (e : κ → ι → E d)
    {s t : ℝ} (sp : 0 < s) (hp : (Fintype.card κ:ℝ)*t ≤ s^2/2)
    (small : ∀ j, μ.ex (fun i => ‖e j i‖^2) ≤ t) :
    ∃ S : Finset ι, 1/2 ≤ μ.pr (fun i => i ∈ S) ∧ ∀ j, ∀ i ∈ S, ‖e j i‖ ≤ s := by
  classical
  let S : Finset ι := Finset.univ.filter fun i => ∀ j, ‖e j i‖ ≤ s
  refine ⟨S,?_,fun j i h => (Finset.mem_filter.mp h).2 j⟩
  have b (i : ι) : s^2*(1 - if i ∈ S then 1 else 0) ≤ ∑ j, ‖e j i‖^2 := by
    by_cases h : i ∈ S
    · rw [ite_eq_left h,sub_self,mul_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have y : ¬ ∀ j, ‖e j i‖ ≤ s := fun k => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
      obtain ⟨j,hj⟩ := not_forall.mp y
      rw [ite_eq_right h, sub_zero,mul_one]
      exact (pow_le_pow_left₀ sp.le (le_of_not_ge hj) 2).trans
        (Finset.single_le_sum (f := fun k => ‖e k i‖^2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j))
  have h := μ.ex_mono b
  rw [Law.ex_const_mul,Law.ex_sub,Law.ex_const,← μ.pr_eq,Law.ex_sum] at h
  have k := h.trans (Finset.sum_le_sum fun j _ => small j)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at k
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos sp)
  linarith only [k,hp]

variable {N : Scale} {f r : ℝ} {G : Type} {Y : Finset G}

theorem prune (μ : Law ↥Y) (e : κ → ↥Y → E d)
    (size : ∀ H : Finset ↥Y, 1/2 ≤ μ.pr (fun i => i ∈ H) →
      H.Nonempty ∧ log (Fintype.card ↥Y:ℝ)-(Fintype.card κ:ℝ)/N.tau f-log 2 ≤ log (H.card:ℝ))
    (fk : (Fintype.card κ:ℝ) ≤ N.R^(0.002:ℝ)) (rp : 0 < r)
    (small : ∀ j, μ.ex (fun i => ‖e j i‖^2) ≤ (r/N.R^10)^2) :
    ∃ A : Finset G, A ⊆ Y ∧ A.Nonempty ∧
      log (Y.card:ℝ)-N.loss (Fintype.card κ) f ≤ log (A.card:ℝ) ∧
      ∀ j, ∀ i : ↥Y, i.val ∈ A → ‖e j i‖ ≤ r/N.R^7 := by
  obtain ⟨H,h,b⟩ := common_mass μ e (div_pos rp (pow_pos N.Rp _)) (N.half_room fk rp) small
  obtain ⟨ne,k⟩ := size H h
  let m : ↥Y ↪ G := Function.Embedding.subtype (fun i => i ∈ Y)
  refine ⟨H.map m,?_,ne.map,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact i.property
  · rw [Finset.card_map, Scale.loss,←sub_sub]
    rwa [Fintype.card_coe] at k
  · intro j i hi
    obtain ⟨i',hi',h'⟩ := Finset.mem_map.mp hi
    have eq : i' = i := Subtype.ext h'
    exact eq ▸ b j i' hi'

end Contract

end BabaiDiameter.LogLog.Bridge
