import BabaiDiameter.LogLog.FrozenRadius

/-! Selection of a small set of points and a stable subgroup with few
exceptional pairs. Maximize the number of selected points under a budget
given by the current weighted logarithmic orbit size. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Finset Real
open scoped Classical

theorem choose_points {L I : Type} [Group L] [Finite L] [Fintype I] [Nonempty I]
    (Z : ℕ) (large : 10^10 ≤ Z) (size : Real.log (Nat.card L) ≤ 2*(Z:ℝ))
    (dim : Fintype.card I ≤ Z) (p : L →* Equiv.Perm I)
    (μ : I → ℝ) (nonneg : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (N : Finset I → ℕ → Subgroup L)
    (anti : ∀ {P Q : Finset I} {r s : ℕ}, P ⊆ Q → r ≤ s → N Q r ≤ N P s)
    (fix : ∀ P r, ∀ g ∈ N P r, ∀ i ∈ P, p g i = i)
    (ab : ∀ P r, r ≤ Z^16 → IsMulCommutative (N P r)) :
    ∃ (P : Finset I) (r : ℕ), (P.card:ℝ) ≤ 64*Real.log (Fintype.card I) ∧
      Z^15 < r ∧ r+4 ≤ Z^16 ∧ N P r = N P (r+4) ∧
      ∀ i, ∑ j ∈ Finset.univ.filter (Bad p (N P r) i), μ j ≤ 1/32 := by
  let candidates := {P : Finset I | ∃ r : ℕ, Z^16 ≤ r + (P.card+1)*(20*Z) ∧
    r+4 ≤ Z^16 ∧ N P r = N P (r+4) ∧
    mean p μ (N P r) + (P.card:ℝ)/64 ≤ log (Fintype.card I)}
  have monotone (P : Finset I) : Monotone (N P) := fun _ _ le => anti (Subset.refl P) le
  have start : (∅ : Finset I) ∈ candidates := by
    have room : 20*Z ≤ Z^16 := by
      have zp : 0 < Z := by omega
      exact (show 20*Z ≤ Z^2 by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)).trans
        (Nat.pow_le_pow_right zp (by decide))
    obtain ⟨r,lo,hi,stable⟩ := stable_radius large size (monotone ∅) room
    refine ⟨r,by simpa using lo,hi,stable,?_⟩
    simpa using (mean_limit (p:=p) (H:=N ∅ r) nonneg total)
  obtain ⟨P,ok,maximal⟩ := Set.exists_max_image candidates Finset.card candidates.toFinite ⟨∅,start⟩
  obtain ⟨r,cost,hi,stable,weight⟩ := ok
  have count := (card_le_univ P).trans dim
  obtain ⟨lo,room⟩ := radius_room large count cost
  refine ⟨P,r,?_,lo,hi,stable,?_⟩
  · linarith only [weight,mean_nonneg (p:=p) (H:=N P r) nonneg]
  intro i
  by_contra! bad
  have fresh : i ∉ P := fun hi => moved bad (fun g hg => fix P r g hg i hi)
  let Q := insert i P
  have eq : Q.card = P.card+1 := card_insert_of_notMem fresh
  obtain ⟨s,ls,hs,ss⟩ := stable_radius large size (monotone Q) room
  have le : N Q s ≤ N P r := anti (subset_insert _ _) (by omega)
  have drop := mean_drop nonneg (ab P r (by omega)) le
    (fun g hg => fix Q s g hg i (mem_insert_self _ _)) bad
  have good : Q ∈ candidates := by
    refine ⟨s,?_,by omega,ss,?_⟩
    · rw [eq,Nat.succ_mul]
      omega
    · rw [eq,Nat.cast_add,Nat.cast_one]
      linarith only [drop,weight]
  have := maximal Q good
  omega

end BabaiDiameter.LogLog.Frozen
