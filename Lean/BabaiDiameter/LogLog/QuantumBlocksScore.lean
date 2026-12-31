import BabaiDiameter.LogLog.QuantumBlocksSquare

/-! A regularized entropy potential. A block of positive rank pays
at most u extra for regularization. On a block of zero rank the
entire mass is already charged to the projection loss. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

namespace Cluster

variable {I J K A : Type} {m d : ℝ}

variable {p u : ℝ}

theorem increment [Fintype K] (up : 0 < u) (q : K → ℝ) (nn : ∀ k, 0 ≤ q k)
    (total : ∑ k, q k = p) (k : K) (peak : ∀ l, q l ≤ q k) :
    let gain := (∑ l, q l*(-log (q l+u)))-p*(-log (p+u))
    0 ≤ gain ∧ p-q k-u ≤ gain := by
  have kp := nn k
  have le : q k ≤ p :=
    (single_le_sum (s:=univ) (f:=q) (fun l _ => nn l) (mem_univ k)).trans_eq total
  have pp := kp.trans le
  have pu := add_pos_of_nonneg_of_pos pp up
  have h (l : K) :
      q l*(1-(q k+u)/(p+u)) ≤ q l*(-log (q l+u)) - q l*(-log (p+u)) := by
    have e := nn l
    have t := log_le_sub_one_of_pos (by positivity : 0 < (q l+u)/(p+u))
    rw [log_div (by positivity) pu.ne'] at t
    have b := div_le_div_of_nonneg_right (add_le_add_left (peak l) u) pu.le
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [b,t]) e
  have g := sum_le_sum (s:=univ) (fun l _ => h l)
  rw [sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,total] at g
  constructor
  · apply le_trans _ g
    exact mul_nonneg pp (sub_nonneg.mpr ((div_le_one pu).mpr (add_le_add_left le u)))
  apply le_trans _ g
  have b : p*((q k+u)/(p+u)) ≤ q k+u := by
    rw [← mul_div_assoc,div_le_iff₀ pu]
    linarith only [mul_nonneg up.le (add_nonneg kp up.le)]
  linarith only [b]

theorem increment_paid [Fintype K] (up : 0 < u) (q : K → ℝ) (nn : ∀ k, 0 ≤ q k)
    (total : ∑ k, q k = p) (k : K) (peak : ∀ l, q l ≤ q k)
    (r : ℕ) {e : ℝ} (en : 0 ≤ e) (zero : r = 0 → p = e) :
    p-q k ≤ ((∑ l, q l*(-log (q l+u)))-p*(-log (p+u))) + r*u + e := by
  obtain ⟨pos,lo⟩ := increment up q nn total k peak
  by_cases h : r = 0
  · rw [h,Nat.cast_zero,zero_mul,add_zero]
    linarith only [pos,nn k,zero h]
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  linarith only [lo,mul_le_mul_of_nonneg_right r1 up.le,en]

variable [Fintype I] [Fintype J] [Fintype K] {w : I → ℝ}

def score (u : ℝ) (w : I → ℝ) (b : I → J) :=
  ∑ j, cell w b j*(-log (cell w b j+u))

theorem score_upper (up : 0 < u) (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (b : I → J) : score u w b ≤ -log u := by
  have h (j : J) : cell w b j*(-log (cell w b j+u)) ≤ cell w b j*(-log u) :=
    mul_le_mul_of_nonneg_left
      (neg_le_neg (log_le_log up (le_add_of_nonneg_left (cell_pos nn b j)))) (cell_pos nn b j)
  apply (sum_le_sum (s:=univ) (fun j _ => h j)).trans_eq
  rw [← Finset.sum_mul,cell_sum,total,one_mul]

theorem score_start (up : 0 < u) (total : ∑ i, w i = 1) :
    -u ≤ score u w (fun _ => ()) := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < 1+u)
  simp only [score,Fintype.sum_unique,cell,Subsingleton.elim (α:=Unit) () default,ite_true,
    total,one_mul]
  linarith only [h]

omit [Fintype J] in
theorem split_cell (w : I → ℝ) (b : I → J) (c : I → K) (j : J) :
    ∑ k, cell w (fun i => (b i,c i)) (j,k) = cell w b j := by
  unfold cell
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : b i = j <;> simp [h]

omit [Fintype K] in
theorem miss (w : I → ℝ) (b : I → J) (c : I → K) (g : J → K) :
    (∑ i, if c i = g (b i) then 0 else w i) =
      ∑ j, (cell w b j-cell w (fun i => (b i,c i)) (j,g j)) := by
  have eq : (∑ j, cell w (fun i => (b i,c i)) (j,g j)) =
      ∑ i, if c i = g (b i) then w i else 0 := by
    unfold cell
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem (b i) (mem_univ _)]
    · simp
    intro j _ ne
    simp [Ne.symm ne]
  rw [sum_sub_distrib,cell_sum,eq,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp_all

theorem prediction [Nonempty K] (up : 0 < u) (nn : ∀ i, 0 ≤ w i)
    (b : I → J) (c : I → K) (r : J → ℕ) (e : J → ℝ)
    (en : ∀ j, 0 ≤ e j) (zero : ∀ j, r j = 0 → cell w b j = e j) :
    ∃ g : J → K, (∑ i, if c i = g (b i) then 0 else w i) ≤
      score u w (fun i => (b i,c i)) - score u w b + (∑ j, (r j:ℝ))*u + ∑ j, e j := by
  let f (j : J) (k : K) := cell w (fun i => (b i,c i)) (j,k)
  choose g _ peak using fun j => univ.exists_max_image (f j) univ_nonempty
  refine ⟨g,?_⟩
  rw [miss,score,Fintype.sum_prod_type,score,Finset.sum_mul,
    ← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun j _ => increment_paid up (f j) (fun k => cell_pos nn _ _)
    (split_cell w b c j) (g j) (fun k => peak j k (mem_univ k)) (r j) (en j) (zero j)

end Cluster
end BabaiDiameter.LogLog.Quantum
