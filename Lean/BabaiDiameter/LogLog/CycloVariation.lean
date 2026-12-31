import BabaiDiameter.LogLog.CycloLagrange

/-! Variation around an arbitrary integer in a finite interval, using a
forward or backward square progression contained in the same interval. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Finset
variable {D L i : ℕ} {a c t : ℂ} {B M H : ℝ}

theorem disk_variation (d1 : 1 ≤ D) (P : ℂ[X]) (deg : P.natDegree < D)
    (ha : 0 < ‖a‖) (spread : 96 * (D:ℝ)^2 * B ≤ ‖a‖)
    (points : ∀ j : ℕ, j ≤ D → ‖P.eval (node c a j)‖ ≤ M)
    (close : ‖t-c‖ ≤ B) :
    (D:ℝ) * ‖P.eval t - P.eval c‖ ≤ M/8 := by
  have nb := (norm_nonneg _).trans close
  have d : 1 ≤ (D:ℝ) := by exact_mod_cast d1
  have point := points 0 (Nat.zero_le _)
  rw [node_zero] at point
  have mp := (norm_nonneg _).trans point
  have h : (D:ℝ)*(B/‖a‖) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ ha,one_mul]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : (D:ℝ) ≤ 96*(D:ℝ)^2) nb).trans spread
  let Q := P - C (P.eval c)
  have degQ : Q.degree < ↑(range (D+1)).card := by
    apply degree_le_natDegree.trans_lt
    rw [Nat.cast_lt,card_range]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (by omega) (by simp))
  have eq := Lagrange.eq_interpolate (v:=node c a) (node_injective c ha).injOn degQ
  have quo (z : ℂ) : Q.eval z = P.eval z - P.eval c := by simp [Q]
  have decomp : range (D+1) = insert 0 (Ico 1 (D+1)) := by
    ext l
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  have weight (j : ℕ) (hj : j ∈ Ico 1 (D+1)) :
      ‖eval t (C (eval (node c a j) Q) * Lagrange.basis (range (D+1)) (node c a) j)‖ ≤
        (2*M)*(B/‖a‖ * 6) := by
    obtain ⟨j1,jD⟩ := mem_Ico.mp hj
    rw [eval_mul,eval_C,norm_mul,quo]
    apply mul_le_mul _ (lagrange_bound ha j1 (Nat.le_of_lt_succ jD) h close)
      (norm_nonneg _) (by positivity)
    exact (norm_sub_le _ _).trans (by linarith only [point,points j (Nat.le_of_lt_succ jD)])
  have estimate : ‖Q.eval t‖ ≤ (D:ℝ) * ((2*M)*(B/‖a‖ * 6)) := by
    have e := congrArg (eval t) eq
    rw [Lagrange.interpolate_apply,eval_finsetSum] at e
    have decomp' (f : ℕ → ℂ) : (∑ j ∈ range (D+1), f j) = f 0 + ∑ j ∈ Ico 1 (D+1), f j := by
      rw [decomp,sum_insert (by simp)]
    rw [decomp',node_zero,quo c,sub_self,map_zero,zero_mul,eval_zero,zero_add] at e
    rw [e]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum weight).trans
    rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul]
  rw [quo] at estimate
  apply (mul_le_mul_of_nonneg_left estimate (Nat.cast_nonneg D)).trans
  have u := mul_le_mul_of_nonneg_left spread mp
  field_simp
  linarith only [u]

theorem square_span (j : ℕ) (hj : j ≤ D) (L : ℕ) :
    L * j^2 ≤ L * D^2 := Nat.mul_le_mul_left L (Nat.pow_le_pow_left hj _)

theorem choose_nodes (room : 2*(L:ℝ)*(D:ℝ)^2 ≤ H) (within : (i:ℝ) ≤ H) :
    ∃ a : ℂ, ‖a‖ = L ∧ ∀ j : ℕ, j ≤ D →
      ∃ b : ℕ, (b:ℝ) ≤ H ∧ node i a j = b := by
  by_cases left : (i:ℝ) + L * (D:ℝ)^2 ≤ H
  · refine ⟨(L:ℂ),Complex.norm_natCast L,?_⟩
    intro j hj
    refine ⟨i + L*j^2,?_,?_⟩
    · have e : (L:ℝ)*(j:ℝ)^2 ≤ L*(D:ℝ)^2 := by exact_mod_cast square_span j hj L
      push_cast
      linarith
    · simp [node]
  · have hi : L * D^2 ≤ i := by
      have e : (L:ℝ)*(D:ℝ)^2 ≤ i := by linarith
      exact_mod_cast e
    refine ⟨-(L:ℂ),by rw [norm_neg,Complex.norm_natCast],?_⟩
    intro j hj
    refine ⟨i - L*j^2,(Nat.cast_le.mpr (Nat.sub_le ..)).trans within,?_⟩
    rw [Nat.cast_sub ((square_span j hj L).trans hi)]
    simp [node,sub_eq_add_neg]

theorem sample_variation (d1 : 1 ≤ D) (P : ℂ[X]) (deg : P.natDegree < D)
    (lp : 0 < L) (spread : 96 * (D:ℝ)^2 * B ≤ L)
    (room : 2*(L:ℝ)*(D:ℝ)^2 ≤ H)
    (points : ∀ j : ℕ, (j:ℝ) ≤ H → ‖P.eval (j:ℂ)‖ ≤ M)
    (within : (i:ℝ) ≤ H) (close : ‖t-(i:ℂ)‖ ≤ B) :
    (D:ℝ) * ‖P.eval t - P.eval (i:ℂ)‖ ≤ M/8 := by
  obtain ⟨a,ha,h⟩ := choose_nodes room within
  apply disk_variation d1 P deg (a:=a) (ha.symm ▸ Nat.cast_pos.mpr lp)
    (ha.symm ▸ spread) _ close
  intro j hj
  obtain ⟨b,hb,e⟩ := h j hj
  rw [e]
  exact points _ hb

end BabaiDiameter.LogLog.Cyclo
