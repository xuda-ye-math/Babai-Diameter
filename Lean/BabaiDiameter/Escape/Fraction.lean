import BabaiDiameter.Motion.Simultaneous
import Shared.Probability.Events

/-! Convert an arbitrary distribution of conjugators into one successful list. -/
set_option autoImplicit false
namespace BabaiDiameter.Escape
open Finset
open scoped commutatorElement
variable {G : Type*} {n : ℕ}

theorem fraction (μ : Law G) (E : Fin n → G → Prop)
    (hit : ∀ i, 1/10^40 ≤ μ.pr (E i)) :
    ∃ g : G, ∃ S : Finset (Fin n), (n:ℝ)/10^40 ≤ S.card ∧ ∀ i ∈ S, E i g := by
  classical
  let score := fun i g => if E i g then (1:ℝ) else 0
  obtain ⟨g,hg⟩ := μ.exists_ex_le (fun g => ∑ i, score i g)
  rw [μ.ex_sum univ score] at hg
  have le := sum_le_sum (s:=univ) (fun i _ => (hit i).trans_eq (μ.pr_eq (E i)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div] at le
  refine ⟨g,univ.filter (fun i => E i g),(le.trans hg).trans_eq ?_,
    fun i hi => (mem_filter.mp hi).2⟩
  simp only [score,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

variable [Group G]

def Frequent (G : Type*) [Group G] : Prop :=
  ∀ z : G, z ≠ 1 → ∃ μ : Law G, ∀ x : G, x ≠ 1 →
    1/10^40 ≤ μ.pr (fun g => ⁅x,g*z*g⁻¹⁆ ≠ 1)

theorem Frequent.list (h : Frequent G) (x : Fin n → G) (nx : ∀ i, x i ≠ 1)
    (z : G) (nz : z ≠ 1) :
    ∃ g : G, ∃ S : Finset (Fin n), (n:ℝ)/10^40 ≤ S.card ∧ ∀ i ∈ S, ⁅x i,g*z*g⁻¹⁆ ≠ 1 := by
  obtain ⟨μ,hit⟩ := h z nz
  exact fraction μ (fun i g => ⁅x i,g*z*g⁻¹⁆ ≠ 1) (fun i => hit _ (nx i))

end BabaiDiameter.Escape
