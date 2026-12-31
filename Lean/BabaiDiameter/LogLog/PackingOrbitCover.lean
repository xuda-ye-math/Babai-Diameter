import BabaiDiameter.LogLog.PackingOrbitAvoid
import BabaiDiameter.LogLog.PackingOrbitRelation

/-! A single seed set both dominates the subdegree relation and contains
a short determining list for each remaining point. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing.Orbit
open Subgroup Equiv Real Finset Depth.Normalizer
variable {I : Type} [Fintype I] {K : Subgroup (Perm I)} {r : ℕ}

private theorem neighbor (least : Least K r) (z : I) (U : Finset I)
    (fit : U.card < r) : ∃ x ∉ U, Near K r z x := by
  obtain ⟨y,_,e⟩ := least.at_point z
  by_contra! h
  have inc : block (hold K {z}) y ⊆ (U : Set I) := by
    intro x hx
    by_contra out
    exact h x out (show Near K r z x from (congrArg Set.ncard (block_eq hx)).le.trans e.le)
  have low := Set.ncard_mono inc
  rw [e,Set.ncard_coe_finset] at low
  exact fit.not_ge low

private theorem lists (trans : Transitive K) (least : Least K r) (bad : ¬Rich K)
    (z : I) (U : Finset I) (fit : 3*U.card < r) :
    ∃ C : Finset I, Disjoint U C ∧ C.card ≤ 3 ∧ (block (hold K C) z).ncard ≤ 100 := by
  classical
  unfold Rich at bad
  push Not at bad
  obtain ⟨A,small,b,out,h⟩ := bad
  obtain ⟨g,hg,rfl⟩ := trans b z
  let S := A.image g
  have sc : S.card ≤ 3 := card_image_le.trans small
  have size (x : I) (hx : x ∈ S) : r ≤ (block (hold K {g b}) x).ncard := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact least.lower _ _ (fun e => out (g.injective e ▸ hy))
  obtain ⟨u,hu,d⟩ := avoid S U size (lt_of_le_of_lt (Nat.mul_le_mul_right _ sc) fit)
  obtain ⟨inside,eq⟩ := hold_single.mp hu
  have bound := transport inside S (g b)
  rw [eq] at bound
  exact ⟨S.image u,d,card_image_le.trans sc,bound.le.trans
    ((transport hg A b).le.trans h.le)⟩

def Witness (K : Subgroup (Perm I)) (r : ℕ) (z : I) (A : Finset I) :=
  (∃ x ∈ A, Near K r z x) ∧ (block (hold K A) z).ncard ≤ 100

private theorem abundant (trans : Transitive K) (least : Least K r) (bad : ¬Rich K)
    (z : I) : Plenty (Witness K r z) r := by
  classical
  intro U fit
  obtain ⟨x,hx,close⟩ := neighbor least z U (by omega)
  obtain ⟨C,d,small,c⟩ := lists trans least bad z U fit
  refine ⟨insert x C,disjoint_insert_right.mpr ⟨hx,d⟩,
    (card_insert_le x C).trans (by omega),⟨x,mem_insert_self _ _,close⟩,?_⟩
  exact (block_le (hold_mono le_rfl (subset_insert x C)) z).trans c

theorem cover (trans : Transitive K) (least : Least K r) (bad : ¬Rich K) :
    ∃ T : Finset I, log r * T.card ≤ 5000*(Fintype.card I:ℝ) ∧
      (∀ z, ∃ x ∈ T, Near K r z x) ∧
      ∀ z ∉ T, (block (hold K T) z).ncard ≤ 100 := by
  obtain ⟨T,small,works⟩ := seed (Nat.one_le_cast.mpr least.positive)
    (Witness K r) (abundant trans least bad)
  refine ⟨T,small,?_,?_⟩
  · intro z
    rcases works z with hz|⟨A,sub,⟨x,hx,close⟩,_⟩
    · exact ⟨z,hz,Near.self K least.positive z⟩
    · exact ⟨x,sub hx,close⟩
  · intro z hz
    obtain ⟨A,sub,_,bound⟩ := (works z).resolve_left hz
    exact (block_le (hold_mono le_rfl sub) z).trans bound

end BabaiDiameter.LogLog.Packing.Orbit
