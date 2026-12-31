import BabaiDiameter.LogLog.DepthCountSteps

/-! Schedule n assignments for each code center. Disjointness of the
test balls ensures that every leaf receives at most n new entries. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth
open Real Finset

namespace Eliminate

theorem max_load {r t n : ℕ} (C : Finset (Bits r))
    (sep : ∀ w ∈ C, ∀ z ∈ C, w ≠ z → 2*t < distance w z) (v : Bits r) :
    load (fun p : C × Fin n => p.1.val) univ t v ≤ n := by
  apply le_trans _ (show (univ : Finset (Fin n)).card ≤ n by simp)
  apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
  intro x hx y hy e
  refine Prod.ext (Subtype.ext ?_) e
  by_contra ne
  have a : distance x.1.val v < t := (mem_filter.mp hx).2
  have b : distance y.1.val v < t := (mem_filter.mp hy).2
  have far := sep x.1.val x.1.property y.1.val y.1.property ne
  have h := distance_triangle x.1.val v y.1.val
  rw [distance_symm v y.1.val] at h
  omega

end Eliminate

open Eliminate in
theorem count_roots {α J : Type} [DecidableEq α] [Fintype J] [DecidableEq J]
    (σ : α → Equiv.Perm J) (E : Finset α) (w : J → ℝ) (nn : ∀ y, 0 ≤ w y)
    (mass : ∑ y, w y = 1) {i r t n d : ℕ} (tp : 1 ≤ t) (fit : 10^5*(i+t) ≤ r)
    (g : Bits r × Bits i → Equiv.Perm J) (a b : Bits r × Bits i → List (J × J))
    (init : ∀ l, (a l).length ≤ d ∧ (b l).length ≤ d ∧
      (cell σ E (a l)).Nonempty ∧ (cell σ E (b l)).Nonempty)
    {ζ : ℝ} (zp : 0 ≤ ζ)
    (tiny : ∀ c : ℕ, c^8 ≤ 2^r → (c:ℝ)*ζ ≤ 1/20)
    (ext : ∀ l, ∀ u v : List (J × J), u.length ≤ d+n → v.length ≤ d+n →
      (cell σ E u).Nonempty → (cell σ E v).Nonempty →
      (∑ y, if (∃ x ∈ cell σ E u, ∃ x' ∈ cell σ E v,
        σ x ((g l)⁻¹ y) = σ x' ((g l)⁻¹ y)) then 0 else w y) ≤ ζ)
    (Z : Finset (Equiv.Perm J))
    (move : ∀ z ∈ Z, 1/10 ≤ ∑ y, if z y=y then 0 else w y)
    (realize : ∀ x y : Bits r × Bits i → α,
      (∀ l, x l ∈ cell σ E (a l)) → (∀ l, y l ∈ cell σ E (b l)) →
      ∃ z ∈ Z, ∀ h : J, ∀ q : Bits r,
        (∀ l : Bits r × Bits i, distance q l.1 < t →
          σ (x l) ((g l)⁻¹ h) = σ (y l) ((g l)⁻¹ h)) → z h = h) :
    Real.sqrt ((2:ℝ)^r) * n / 20 ≤ log (Z.card:ℝ) := by
  obtain ⟨C,size,sep,volume⟩ := codes tp fit
  have cost (q : Bits r) : ((region i t q).card:ℝ)*ζ ≤ 1/20 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_region i t q).le) zp).trans
      (tiny _ (volume q))
  have h := Eliminate.steps σ E w nn mass g cost ext (fun p : C × Fin n => p.1.val) univ a b Z
    (fun l => ⟨Nat.add_le_add (init l).1 (max_load C sep l.1),
      Nat.add_le_add (init l).2.1 (max_load C sep l.1)⟩) (fun l => (init l).2.2) move realize
  rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul] at h
  have centers : Real.sqrt ((2:ℝ)^r) ≤ (C.card:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast size⟩
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right centers (Nat.cast_nonneg _)) (by norm_num)).trans h

end BabaiDiameter.LogLog.Depth
