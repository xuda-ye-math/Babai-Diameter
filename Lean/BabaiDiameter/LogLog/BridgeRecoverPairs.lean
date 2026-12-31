import BabaiDiameter.LogLog.BridgeRecoverSelection

/-! An element is determined by a short tuple of letters and their conjugates, even if its test set varies. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog

open Real Vtlean.NonVN
open scoped Classical

theorem recover {G : Type} [Group G] {M : ℕ} (A B : Finset G)
    (ne : A.Nonempty) (S : Set G) (chains : ShortChains S M) (short : (ball A 2:Set G) ⊆ S)
    (tests : ∀ t ∈ A, ∃ E : Finset G, (E:Set G) ⊆ S ∧
      (∀ u ∈ E, u ∈ B ∧ t*u*t⁻¹ ∈ B) ∧ (∀ z ∈ ball A 2, (∀ u ∈ E, Commute z u) → z = 1)) :
    Real.log (A.card:ℝ) ≤ 2*M*Real.log (B.card:ℝ) := by
  by_cases h : ∃ z ∈ A, z ≠ 1
  swap
  · have small : A.card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun t ht s hs => ?_)
      have id (u : G) (hu : u ∈ A) : u = 1 := by
        by_contra bad
        exact h ⟨u,hu,bad⟩
      rw [id _ ht,id _ hs]
    have eq := small.antisymm (Finset.card_pos.mpr ne)
    rw [eq,Nat.cast_one,log_one]
    exact mul_nonneg (by positivity) (Records.log_nat _)
  obtain ⟨z,hz,nz⟩ := h
  have pick (t : ↥A) : ∃ u : Fin M → ↥B, (∀ i, t.val*(u i).val*t.val⁻¹ ∈ B) ∧
      ∀ y ∈ ball A 2, (∀ i, Commute y (u i).val) → y = 1 := by
    obtain ⟨E,small,mem,test⟩ := tests _ t.property
    obtain ⟨T,sub,n,det⟩ := Recovery.detect S chains short small test
    have nt : T.Nonempty := by
      by_contra no
      exact nz (det z (subset_ball (by norm_num : (1:ℝ) ≤ 2) hz)
        (fun u hu => (no ⟨u,hu⟩).elim))
    obtain ⟨f,surj⟩ := Recovery.fill nt n
    refine ⟨fun i => ⟨(f i).val,(mem _ (sub (f i).property)).1⟩,
      fun i => (mem _ (sub (f i).property)).2,?_⟩
    intro y hy k
    apply det y hy
    intro x hx
    obtain ⟨i,hi⟩ := surj ⟨x,hx⟩
    have g : Commute y (f i).val := k i
    rwa [hi] at g
  choose u mem det using pick
  let code (t : ↥A) (i : Fin M) : ↥B × ↥B :=
    (u t i,⟨t.val*(u t i).val*t.val⁻¹,mem t i⟩)
  have inject : Function.Injective code := by
    intro t s eq
    apply Subtype.ext
    apply Eq.symm
    apply inv_mul_eq_one.mp
    apply det t _ (Recovery.both t.property s.property)
    intro i
    have a : (u t i).val = (u s i).val := congrArg (fun w => w.1.val) (congrFun eq i)
    have b : t.val*(u t i).val*t.val⁻¹ = s.val*(u s i).val*s.val⁻¹ :=
      congrArg (fun w => w.2.val) (congrFun eq i)
    rw [←a] at b
    exact Recovery.same_image b
  have size := Fintype.card_le_of_injective code inject
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,
    ← sq,←pow_mul] at size
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using Recovery.count ne size

end BabaiDiameter.LogLog
