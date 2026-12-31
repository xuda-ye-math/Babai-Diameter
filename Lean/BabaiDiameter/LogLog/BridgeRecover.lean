import BabaiDiameter.LogLog.BridgeRecoverPairs

/-! The largest conjugacy image has a transversal retaining a controlled fraction of the logarithmic size. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog

open Real Vtlean.NonVN
open scoped Classical

theorem recovered_orbit {G : Type} [Group G] {M : ℕ} (A : Finset G) (one : 1 ∈ A)
    (S : Set G) (chains : ShortChains S M) (short : (ball A 2:Set G) ⊆ S)
    (test : ∀ z ∈ ball A 2, (∀ u ∈ A, Commute z u) → z = 1) :
    ∃ x ∈ A, ∃ Y : Finset G, Y ⊆ A ∧ Y.Nonempty ∧ Set.InjOn (fun a => a⁻¹*x*a) Y ∧
      Real.log (A.card:ℝ) ≤ M*Real.log (Y.card:ℝ) := by
  have ne : A.Nonempty := ⟨1,one⟩
  have small : (A:Set G) ⊆ S := fun _ h => short (subset_ball (by norm_num : (1:ℝ) ≤ 2) h)
  obtain ⟨T,sub,n,det⟩ := Recovery.detect S chains short small test
  let orb := fun x : G => A.image (fun a => a⁻¹*x*a)
  obtain ⟨x,hx,best⟩ := Finset.exists_max_image A (fun z => (orb z).card) ne
  have embed (t : ↥T) : Nonempty (↥(orb t.val) ↪ ↥(orb x)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe,Fintype.card_coe]
      exact best _ (sub t.property))
  let e := fun t : ↥T => Classical.choice (embed t)
  let u (a : ↥A) (t : ↥T) : ↥(orb t.val) :=
    ⟨a.val⁻¹*t.val*a.val,Finset.mem_image_of_mem _ a.property⟩
  let code (a : ↥A) (t : ↥T) := e t (u a t)
  have inj : Function.Injective code := by
    intro a b same
    apply Subtype.ext
    apply Eq.symm
    apply mul_inv_eq_one.mp
    apply det _ (Recovery.both_rev a.property b.property)
    intro t ht
    have k := (e ⟨t,ht⟩).injective (congrFun same ⟨t,ht⟩)
    have c : a.val⁻¹*t*a.val = b.val⁻¹*t*b.val := congrArg Subtype.val k
    have eq : (a.val⁻¹)*t*(a.val⁻¹)⁻¹ = (b.val⁻¹)*t*(b.val⁻¹)⁻¹ := by
      rwa [inv_inv,inv_inv]
    have h := Recovery.same_image eq
    rwa [inv_inv] at h
  have size := Fintype.card_le_of_injective code inj
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at size
  have count := (Recovery.count ne size).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n.le) (Records.log_nat _))
  obtain ⟨Y,hy,i,h⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun a => a⁻¹*x*a) (A:Set G) (orb x)
    (by unfold orb; rw [Finset.coe_image]; exact Set.surjOn_image _ _)
  have ny : Y.Nonempty := Finset.Nonempty.of_image (f := fun a => a⁻¹*x*a)
    (h.symm ▸ ne.image _)
  rw [← h,Finset.card_image_of_injOn i] at count
  exact ⟨x,hx,Y,fun _ y => hy y,ny,i,count⟩

end BabaiDiameter.LogLog
