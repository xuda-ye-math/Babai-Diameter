import BabaiDiameter.LogLog.QuantumBand

/-! Rounded multiplicities and the change of diagonal weights. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Replicas

variable {ι : Type} [Fintype ι] {N d : ℕ}

theorem floor_counts (a : ι → ℝ) (nn : ∀ i, 0 ≤ a i) (total : ∑ i, a i = 1)
    (rank : (univ.filter fun i => a i ≠ 0).card ≤ d) (N : ℕ) :
    ∃ b : ι → ℕ, (∀ i, b i ≤ N) ∧ (∀ i, (b i:ℝ) ≤ N*a i) ∧
      N ≤ (∑ i, b i)+d ∧ (∑ i, b i) ≤ N := by
  let b (i : ι) := ⌊(N:ℝ)*a i⌋₊
  have cap (i : ι) : b i ≤ N := by
    have h := (single_le_sum (s:=univ) (f:=a) (fun j _ => nn j) (mem_univ i)).trans_eq total
    exact Nat.floor_le_of_le ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)).trans_eq
      (mul_one _))
  have low (i : ι) : (b i:ℝ) ≤ N*a i :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (nn i))
  have high (i : ι) : (N:ℝ)*a i ≤ b i + (if a i ≠ 0 then (1:ℝ) else 0) := by
    by_cases h : a i = 0
    · simp [h,b]
    rw [ite_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  have u := sum_le_sum (s:=univ) (fun i _ => low i)
  have l := sum_le_sum (s:=univ) (fun i _ => high i)
  rw [← Finset.mul_sum,total,mul_one] at u
  rw [← Finset.mul_sum,total,mul_one,sum_add_distrib,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one] at l
  refine ⟨b,cap,low,?_,by exact_mod_cast u⟩
  exact_mod_cast l.trans (add_le_add_right (Nat.cast_le (α:=ℝ) |>.mpr rank) _)

theorem normalized {a : ι → ℝ} {b : ι → ℕ} {r : ℕ} (totala : ∑ i, a i = 1)
    (totalb : ∑ i, b i = r) (low : ∀ i, (b i:ℝ) ≤ N*a i)
    (le : N ≤ r+d) (hi : r ≤ N) (nd : d < N) :
    (∑ i, |(b i:ℝ)/r-a i|) ≤ 2*(d:ℝ)/N := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hi' : (r:ℝ) ≤ N := by exact_mod_cast hi
  have single (i : ι) : |(b i:ℝ)/r-a i| ≤ (b i:ℝ)/r-(b i:ℝ)/N + (a i-(b i:ℝ)/N) := by
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (b i)) rp hi'
    have t := (div_le_iff₀' np).mpr (low i)
    exact abs_le.mpr ⟨by linarith only [h],by linarith only [t]⟩
  apply (sum_le_sum (s:=univ) (fun i _ => single i)).trans
  have hb : ∑ i, (b i:ℝ) = r := by exact_mod_cast totalb
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_div,← sum_div,
    hb,totala,div_self rp.ne']
  have t : (N:ℝ) ≤ r+d := by exact_mod_cast le
  field_simp
  linarith only [t]

def bit (m : ℕ) (p : Fin N) : ℝ := if p.val < m then 1 else 0

theorem bit_sum {m : ℕ} (le : m ≤ N) : ∑ p : Fin N, bit m p = (m:ℝ) := by
  have eq : (range N).filter (fun j => j < m) = range m := by
    ext j
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    omega
  unfold bit
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then (1:ℝ) else 0),
    ← sum_filter,eq,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem bit_diff_of_le {m n : ℕ} (mn : m ≤ n) (hi : n ≤ N) :
    ∑ p : Fin N, (bit m p-bit n p)^2 = |(m:ℝ)-n| := by
  have eq (p : Fin N) : (bit m p-bit n p)^2 = bit n p-bit m p := by
    unfold bit
    split <;> split <;> norm_num
    omega
  simp_rw [eq]
  rw [sum_sub_distrib,bit_sum hi,bit_sum (mn.trans hi),
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr mn))]

theorem bit_diff {m n : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    ∑ p : Fin N, (bit m p-bit n p)^2 = |(m:ℝ)-n| := by
  rcases le_total m n with h | h
  · exact bit_diff_of_le h hn
  rw [abs_sub_comm,← bit_diff_of_le h hm]
  exact sum_congr rfl fun p _ => sub_sq_comm _ _

end Replicas
end BabaiDiameter.LogLog.Quantum
