import BabaiDiameter.LogLog.DepthCodeVolume

/-! A largest separated family covers the cube at twice the test radius.
Bounding the number of points covered by one center gives the required
number of disjoint test balls. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
variable {r i t : ℕ}

namespace Code

def separated (t : ℕ) (C : Finset (Bits r)) :=
  ∀ w ∈ C, ∀ z ∈ C, w ≠ z → 2*t < distance w z

def closed (t : ℕ) (w : Bits r) :=
  Finset.univ.filter fun z => distance w z ≤ 2*t

theorem covering (r t : ℕ) :
    ∃ C : Finset (Bits r), separated t C ∧ Finset.univ ⊆ C.biUnion (closed t) := by
  classical
  let D := Finset.univ.filter (separated (r:=r) t)
  have mem (C : Finset (Bits r)) : C ∈ D ↔ separated t C := by simp [D]
  have empty : ∅ ∈ D := (mem _).mpr (by simp [separated])
  obtain ⟨C,hc,maximum⟩ := D.exists_max_image Finset.card ⟨_,empty⟩
  have pair := (mem C).mp hc
  refine ⟨C,pair,?_⟩
  intro w _
  by_contra out
  have far (z : Bits r) (hz : z ∈ C) : 2*t < distance z w := by
    apply lt_of_not_ge
    intro h
    exact out (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  have new : w ∉ C := by
    intro h
    simpa [distance] using far w h
  have ext : separated t (insert w C) := by
    intro u hu v hv ne
    rcases Finset.mem_insert.mp hu with rfl|hu <;>
      rcases Finset.mem_insert.mp hv with h|hv
    · exact (ne h.symm).elim
    · rw [distance_symm]
      exact far v hv
    · rw [h]
      exact far u hu
    exact pair _ hu _ hv ne
  have bad := maximum _ ((mem _).mpr ext)
  rw [Finset.card_insert_of_notMem new] at bad
  exact Nat.not_succ_le_self _ bad

theorem number (fit : 10^5*(i+t) ≤ r) (C : Finset (Bits r))
    (cover : Finset.univ ⊆ C.biUnion (closed t)) : 2^r ≤ C.card^2 := by
  obtain ⟨w,_,maximum⟩ := Finset.univ.exists_max_image
    (fun z : Bits r => (closed t z).card) Finset.univ_nonempty
  let b := (closed t w).card
  have full : 2^r ≤ C.card * b := by
    have h := (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul C (fun z => (closed t z).card) b
        (fun z _ => maximum z (Finset.mem_univ _))))
    simpa only [Finset.card_univ,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      smul_eq_mul] using h
  have small : b^2 ≤ 2^r := by
    have h := volume fit w (closed t w) (fun _ hz => (Finset.mem_filter.mp hz).2)
    have bp : 0 < b := Finset.card_pos.mpr ⟨w,by simp [closed,distance]⟩
    have le : b ≤ b * 2^i := Nat.le_mul_of_pos_right b (by positivity)
    exact (Nat.pow_le_pow_right bp (by decide : 2 ≤ 8)).trans
      ((Nat.pow_le_pow_left le 8).trans h)
  have le : b ≤ C.card := by
    by_contra! h
    rw [sq] at small
    exact (Nat.mul_lt_mul_of_pos_right h (Nat.zero_le _ |>.trans_lt h)).not_ge
      (small.trans full)
  rw [sq]
  exact full.trans (Nat.mul_le_mul_left _ le)

end Code

theorem codes {i t r : ℕ} (p : 1 ≤ t) (fit : 10^5*(i+t) ≤ r) :
    ∃ C : Finset (Bits r), 2^r ≤ C.card^2 ∧
      (∀ w ∈ C, ∀ z ∈ C, w ≠ z → 2*t < distance w z) ∧
      (∀ w : Bits r, ((Finset.univ.filter fun y => distance w y < t).card * 2^i)^8 ≤ 2^r) := by
  obtain ⟨C,pair,cover⟩ := Code.covering r t
  refine ⟨C,Code.number fit C cover,pair,?_⟩
  intro w
  apply Code.volume fit w
  intro z hz
  have h := (Finset.mem_filter.mp hz).2
  rw [two_mul]
  exact (lt_trans h (lt_add_of_pos_right t p)).le

end BabaiDiameter.LogLog.Depth
