import BabaiDiameter.Basic

/-! A three-parameter averaging argument. All endpoints of the finite grids
are included explicitly, including the extra shift of the single energy. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset

noncomputable def gridLoss (H : ℕ → ℕ → ℕ → ℝ) (i j m : ℕ) :=
  (H i (j+1) m - H i j m) + (H i (j+1) m - H i (j+1) (m+1))

structure GridBounds (F : ℕ → ℕ → ℝ) (H : ℕ → ℕ → ℕ → ℝ)
    (I N M : ℕ) (L D : ℝ) : Prop where
  advance : ∀ i < I, ∀ m < M, H i N m - H i 0 m ≤ L
  shift : ∀ i < I, F i (N+1) - F i 1 ≤ L
  across : ∀ j < N, F 0 (j+1) - F I (j+1) ≤ L
  compare : ∀ i < I, ∀ j < N,
    H i (j+1) 0 - H i (j+1) M ≤ D + F i (j+2) - F (i+1) (j+1)

namespace GridBounds
variable {F : ℕ → ℕ → ℝ} {H : ℕ → ℕ → ℕ → ℝ} {I N M : ℕ} {L D : ℝ}
  (h : GridBounds F H I N M L D)
include h

theorem row {i : ℕ} (hi : i < I) :
    ∑ j ∈ range N, ∑ m ∈ range M, gridLoss H i j m ≤
      M*L + (N*D + L) + ∑ j ∈ range N, (F i (j+1) - F (i+1) (j+1)) := by
  have horizontal :
      ∑ j ∈ range N, ∑ m ∈ range M, (H i (j+1) m - H i j m) ≤ M*L := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _m ∈ range M, L := by
        apply sum_le_sum
        intro m hm
        rw [sum_range_sub (fun j => H i j m)]
        exact h.advance _ hi _ (mem_range.mp hm)
      _ = _ := by simp
  have vertical :
      ∑ j ∈ range N, ∑ m ∈ range M, (H i (j+1) m - H i (j+1) (m+1)) ≤
        N*D + L + ∑ j ∈ range N, (F i (j+1) - F (i+1) (j+1)) := by
    calc
      _ ≤ ∑ j ∈ range N, (D + (F i (j+2) - F i (j+1)) +
            (F i (j+1) - F (i+1) (j+1))) := by
        apply sum_le_sum
        intro j hj
        rw [sum_range_sub']
        exact (h.compare i hi j (mem_range.mp hj)).trans_eq (by ring)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
          sum_range_sub (fun j => F i (j+1))]
        exact add_le_add (add_le_add le_rfl (h.shift i hi)) le_rfl
  simp only [gridLoss,sum_add_distrib]
  exact (add_le_add horizontal vertical).trans_eq (by ring)

theorem total :
    ∑ i ∈ range I, ∑ j ∈ range N, ∑ m ∈ range M, gridLoss H i j m ≤
      I * (M*L + (N*D + L)) + N*L := by
  apply (sum_le_sum (s := range I) (fun i hi => h.row (mem_range.mp hi))).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _j ∈ range N, L := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_range_sub' (fun i => F i (j+1))]
      exact h.across j (mem_range.mp hj)
    _ = _ := by simp

theorem select (ip : 0 < I) (np : 0 < N) (mp : 0 < M) :
    ∃ i < I, ∃ j < N, ∃ m < M,
      gridLoss H i j m ≤ L/N + D/M + L/(N*M) + L/(I*M) := by
  let B := L/N + D/M + L/(N*M) + L/(I*M)
  have count : I * (M*L + (N*D + L)) + N*L =
      ∑ _i ∈ range I, ∑ _j ∈ range N, ∑ _m ∈ range M, B := by
    simp only [sum_const,card_range,nsmul_eq_mul]
    unfold B
    field_simp
    ring
  obtain ⟨i,hi,le⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr ip.ne') (h.total.trans_eq count)
  obtain ⟨j,hj,le'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr np.ne') le
  obtain ⟨m,hm,fin⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr mp.ne') le'
  exact ⟨i,mem_range.mp hi,j,mem_range.mp hj,m,mem_range.mp hm,fin⟩

end GridBounds
end BabaiDiameter
