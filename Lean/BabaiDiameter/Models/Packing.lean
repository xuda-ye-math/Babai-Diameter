import BabaiDiameter.Foundations.Balls

/-! Combine separated endpoints on different scales. Only the two ball
systems and their product inequalities are used in the packing argument. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset Real
variable {G : Type*} [Group G]

theorem separated_products (U : BallSystem G) {r : ℝ} (rp : 0 ≤ r)
    {A B : Finset G} (small : B ⊆ U.sets r)
    (sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x⁻¹ * y ∉ U.sets (r+r)) :
    Set.InjOn (fun p : G × G => p.1 * p.2) (↑(A ×ˢ B) : Set (G × G)) := by
  rintro ⟨x,b⟩ h ⟨y,c⟩ k eq
  obtain ⟨hx,hb⟩ := mem_product.mp h
  obtain ⟨hy,hc⟩ := mem_product.mp k
  change x*b = y*c at eq
  have same : x = y := by
    by_contra ne
    have id : x⁻¹ * y = b * c⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq, mul_inv_cancel_right]
    exact sep x hx y hy ne (id.symm ▸ U.mul rp rp (small hb) (U.inv (small hc)))
  subst y
  rw [mul_left_cancel eq]

/-- The product at stage n is small enough to serve as every suffix in stage n+1. -/
theorem packing_induction (V U : BallSystem G) {L R a : ℝ} (lp : 0 ≤ L)
    (rp : 0 < R) (n : ℕ)
    (supply : ∀ i : ℕ, i < n →
      let t := (10:ℝ)^(8*i) * R
      ∃ D : Finset G, D.Nonempty ∧ a ≤ log (D.card : ℝ) ∧ D ⊆ V.sets L ∧
        D ⊆ U.sets (100*t) ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x⁻¹*y ∉ U.sets (t/2000)) :
    ∃ B : Finset G, B.Nonempty ∧ n*a ≤ log (B.card : ℝ) ∧ B ⊆ V.sets (n*L) ∧
      B ⊆ U.sets (10^(8*n)*R/4000) := by
  classical
  induction n with
  | zero =>
    refine ⟨{1},singleton_nonempty _,by simp,singleton_subset_iff.mpr (V.one (by simp)),
      singleton_subset_iff.mpr (U.one (by positivity))⟩
  | succ n ih =>
    obtain ⟨B,hb,bc,bv,bu⟩ := ih (fun i hi => supply i (Nat.lt_succ_of_lt hi))
    obtain ⟨D,hd,dc,dv,du,sep⟩ := supply n (Nat.lt_succ_self n)
    let t := (10:ℝ)^(8*n)*R
    have tp : 0 < t := by unfold t; positivity
    let C := (D ×ˢ B).image (fun p => p.1 * p.2)
    have eq : C.card = D.card * B.card := by
      unfold C
      rw [card_image_iff.mpr (separated_products U (by positivity : 0 ≤ t/4000) bu
        (by rw [show t/4000+t/4000 = t/2000 by ring]; exact sep)), card_product]
    have dp := card_pos.mpr hd
    have bp := card_pos.mpr hb
    refine ⟨C, card_pos.mp (by rw [eq]; positivity), ?_, ?_, ?_⟩
    · rw [eq, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_succ]
      linarith only [dc,bc]
    · intro g hg
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hg
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact V.mul lp (by positivity) (dv hx) (bv hy)
    · intro g hg
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hg
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have len : 100*t + t/4000 ≤ 10^(8*(n+1))*R/4000 := by
        rw [Nat.mul_succ, pow_add, mul_right_comm ((10:ℝ)^(8*n)) ((10:ℝ)^8)]
        change 100*t + t/4000 ≤ t*10^8/4000
        linarith only [tp]
      exact U.mono len (U.mul (by positivity) (by positivity) (du hx) (bu hy))

theorem packing_volume (V U : BallSystem G) {L R a B : ℝ} (lp : 0 ≤ L)
    (rp : 0 < R) (n : ℕ) (fit : n*L ≤ B)
    (supply : ∀ i : ℕ, i < n →
      let t := (10:ℝ)^(8*i) * R
      ∃ D : Finset G, D.Nonempty ∧ a ≤ log (D.card : ℝ) ∧ D ⊆ V.sets L ∧
        D ⊆ U.sets (100*t) ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x⁻¹*y ∉ U.sets (t/2000)) :
    n*a ≤ log ((V.sets B).card : ℝ) := by
  obtain ⟨T,ne,bound,sub,_⟩ := packing_induction V U lp rp n supply
  exact bound.trans (log_le_log (Nat.cast_pos.mpr (card_pos.mpr ne))
    (Nat.cast_le.mpr (card_le_card (sub.trans (V.mono fit)))))

end BabaiDiameter
