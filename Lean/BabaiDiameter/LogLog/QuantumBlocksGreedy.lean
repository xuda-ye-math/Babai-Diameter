import BabaiDiameter.LogLog.QuantumBlocksPredict

/-! Refine by one observable whenever the potential gain exceeds 1/m.
The potential is bounded independently of the number of observables. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

namespace Cluster

variable {I J K A : Type} {m d : ℝ}

theorem steps (big : 10^10 ≤ m) :
    ∃ n : ℕ, (n:ℝ) ≤ m^3 ∧ 2*m < (n:ℝ)/m-1 := by
  have p : 1 ≤ m := by linarith only [big]
  have mp := zero_lt_one.trans_le p
  refine ⟨⌈4*m^2⌉₊,?_,?_⟩
  · apply (ceil_above (by nlinarith only [p] : 1 ≤ 4*m^2)).trans
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [big] : 8 ≤ m)
      (sq_nonneg m)]
  rw [lt_sub_iff_add_lt,lt_div_iff₀ mp]
  apply lt_of_lt_of_le _ (Nat.le_ceil _)
  nlinarith only [big]

theorem accumulated (big : 10^10 ≤ m) {n : ℕ} (hn : (n:ℝ) ≤ m^3) :
    (n:ℝ)*(1/m^80) ≤ 1/m^40 := by
  have p : 1 ≤ m := by linarith only [big]
  have mp := zero_lt_one.trans_le p
  have h : m^3 ≤ m^40 := pow_le_pow_right₀ p (by decide)
  field_simp
  exact hn.trans h

theorem stop [Fintype I] [Fintype K] (R : Matrix I I ℂ)
    (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (big : 10^10 ≤ m) {u : ℝ} (up : 0 < u) (small : u ≤ 1) (room : -log u ≤ 2*m)
    (c : A → I → K) (cost : ∀ a, off R (c a) ≤ 1/m^80) :
    ∃ (J : Type) (_ : Fintype J) (b : I → J),
      (∀ i j, (∀ a, c a i = c a j) → b i = b j) ∧ off R b ≤ 1/m^40 ∧
      ∀ a, score u w (fun i => (b i,c a i))-score u w b ≤ 1/m := by
  by_contra no
  have climb (n : ℕ) (hn : (n:ℝ) ≤ m^3) :
      ∃ (J : Type) (_ : Fintype J) (b : I → J),
        (∀ i j, (∀ a, c a i = c a j) → b i = b j) ∧
        off R b ≤ (n:ℝ)*(1/m^80) ∧ (n:ℝ)/m-1 ≤ score u w b := by
    induction n with
    | zero =>
      refine ⟨Unit,inferInstance,fun _ => (),fun _ _ _ => rfl,?_,?_⟩
      · simp [off]
      apply le_trans _ (score_start up total)
      simp [small]
    | succ n ih =>
      have h : (n:ℝ) ≤ m^3 := (Nat.cast_le.mpr (Nat.le_succ n)).trans hn
      obtain ⟨J,ft,b,pay,bound,low⟩ := ih h
      have e : ∃ a, 1/m < score u w (fun i => (b i,c a i))-score u w b := by
        by_contra! bad
        exact no ⟨J,ft,b,pay,bound.trans (accumulated big h),bad⟩
      obtain ⟨a,ha⟩ := e
      refine ⟨J × K,inferInstance,fun i => (b i,c a i),?_,?_,?_⟩
      · exact fun i j hij => Prod.ext (pay i j hij) (hij a)
      · apply (off_refine R b (c a)).trans
        rw [Nat.cast_succ,add_mul,one_mul]
        exact add_le_add bound (cost a)
      rw [Nat.cast_succ,add_div]
      linarith only [ha,low]
  obtain ⟨n,hn,top⟩ := steps big
  obtain ⟨J,ft,b,_,_,low⟩ := climb n hn
  exact not_lt_of_ge ((low.trans (score_upper up nn total b)).trans room) top

end Cluster
end BabaiDiameter.LogLog.Quantum
