import BabaiDiameter.LogLog.QuantumBlocksScore

/-! A most likely tile in each cell supplies a unit phase. If the
regularized entropy gain is small, its prediction error is small. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

namespace Cluster

variable {I J K A : Type} {m d : ℝ}

variable [Fintype I] {w : I → ℝ}

theorem representatives (z : I → ℂ) (uni : ∀ i, ‖z i‖ = 1) (c : I → K)
    (near : ∀ i j, c i = c j → ‖z i-z j‖^2 ≤ 2/m^2) (g : J → K) :
    ∃ ζ : J → ℂ, (∀ j, ‖ζ j‖ = 1) ∧
      ∀ i j, c i = g j → ‖z i-ζ j‖^2 ≤ 2/m^2 := by
  have h (j : J) : ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ i, c i = g j → ‖z i-t‖^2 ≤ 2/m^2 := by
    by_cases e : ∃ i, c i = g j
    · obtain ⟨i,hi⟩ := e
      exact ⟨z i,uni i,fun k hk => near k i (hk.trans hi.symm)⟩
    exact ⟨1,norm_one,fun i hi => False.elim (e ⟨i,hi⟩)⟩
  choose ζ unit close using h
  exact ⟨ζ,unit,fun i j => close j i⟩

theorem predict_phase (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (z : I → ℂ) (uni : ∀ i, ‖z i‖ = 1) (b : I → J) (c : I → K)
    (big : 10^10 ≤ m) (near : ∀ i j, c i = c j → ‖z i-z j‖^2 ≤ 2/m^2)
    (g : J → K) (err : (∑ i, if c i = g (b i) then 0 else w i) ≤ 3/m) :
    ∃ ζ : J → ℂ, (∀ j, ‖ζ j‖ = 1) ∧ (∑ i, w i*‖z i-ζ (b i)‖^2) ≤ 100/m := by
  have mp : 0 < m := by linarith only [big]
  obtain ⟨ζ,unit,hit⟩ := representatives z uni c near g
  have point (i : I) : w i*‖z i-ζ (b i)‖^2 ≤
      w i*(2/m^2) + 4*(if c i = g (b i) then 0 else w i) := by
    by_cases h : c i = g (b i)
    · rw [ite_eq_left h,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (hit i (b i) h) (nn i)
    rw [ite_eq_right h,mul_comm 4]
    apply le_add_of_nonneg_of_le (mul_nonneg (nn i) (by positivity))
    apply mul_le_mul_of_nonneg_left _ (nn i)
    have t := norm_sub_le (z i) (ζ (b i))
    rw [uni,unit] at t
    exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans (by norm_num)
  refine ⟨ζ,unit,(sum_le_sum (s:=univ) (fun i _ => point i)).trans ?_⟩
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,total,one_mul]
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left err (by norm_num : (0:ℝ) ≤ 4))).trans
  field_simp
  linarith only [big]

def reg (d m : ℝ) := 1/(4*d*m)

theorem reg_bound (dp : 1 ≤ 2*d) (big : 10^10 ≤ m) (size : log (4*d) ≤ m) :
    0 < reg d m ∧ reg d m ≤ 1 ∧ -log (reg d m) ≤ 2*m ∧ 4*d*reg d m = 1/m := by
  have p : 1 ≤ m := by linarith only [big]
  have mp := zero_lt_one.trans_le p
  have d1 : 1 ≤ 4*d := by linarith only [dp]
  have pd := zero_lt_one.trans_le d1
  unfold reg
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le d1 p),?_,?_⟩
  · rw [one_div,log_inv,neg_neg,log_mul pd.ne' mp.ne']
    linarith only [size,log_le_self mp.le]
  have e : 0 < d := by linarith only [dp]
  field_simp

variable {ρ : Matrix I I ℂ}

def weight (ρ : Matrix I I ℂ) (i : I) := (ρ i i).re

theorem weight_pos (st : State ρ) (i : I) : 0 ≤ weight ρ i :=
  (Complex.nonneg_iff.mp st.1.diag_nonneg).1

theorem weight_sum (st : State ρ) : ∑ i, weight ρ i = 1 := by
  unfold weight
  rw [← Complex.re_sum]
  exact st.re

theorem rank_low (st : State ρ) (rank : (ρ.rank:ℝ) ≤ 2*d) : 1 ≤ 2*d := by
  have h : ρ ≠ 0 := by intro e; simpa [e] using st.2
  exact le_trans (by exact_mod_cast (show 1 ≤ ρ.rank from rank_pos_iff.mpr h)) rank

theorem predict_regularized [DecidableEq I] [Fintype J] [Fintype K]
    (st : State ρ) (rank : (ρ.rank:ℝ) ≤ 2*d) (big : 10^10 ≤ m) (size : log (4*d) ≤ m)
    (b : I → J) (Q : J → Matrix I I ℂ)
    (cap : (∑ j, ((Q j).rank:ℝ)) ≤ 4*d)
    (charge : (∑ j, ((1-Q j)*mask b j*CFC.sqrt ρ).frobeniusNorm^2) ≤ 1/m^30)
    (c : I → K) (z : I → ℂ) (uni : ∀ i, ‖z i‖ = 1)
    (near : ∀ i j, c i = c j → ‖z i-z j‖^2 ≤ 2/m^2)
    (low : score (reg d m) (weight ρ) (fun i => (b i,c i)) - score (reg d m) (weight ρ) b ≤ 1/m) :
    ∃ ζ : J → ℂ, (∀ j, ‖ζ j‖ = 1) ∧ (∑ i, weight ρ i*‖z i-ζ (b i)‖^2) ≤ 100/m := by
  have : Nonempty K := by
    by_contra! h
    have s := weight_sum st
    have : IsEmpty I := Function.isEmpty c
    simp at s
  obtain ⟨up,_,_,fee⟩ := reg_bound (rank_low st rank) big size
  obtain ⟨g,cost⟩ := prediction up (weight_pos st) b c (fun j => (Q j).rank)
    (fun j => ((1-Q j)*mask b j*CFC.sqrt ρ).frobeniusNorm^2) (fun _ => sq_nonneg _)
    (empty_loss st b Q)
  apply predict_phase (weight_pos st) (weight_sum st) z uni b c big near g
  apply cost.trans
  apply (add_le_add (add_le_add low (mul_le_mul_of_nonneg_right cap up.le))
    (charge.trans (budget big).2)).trans_eq
  rw [fee]
  ring

end Cluster
end BabaiDiameter.LogLog.Quantum
