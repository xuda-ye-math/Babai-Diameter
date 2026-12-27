import BabaiDiameter.FactorAction.Inner
import BabaiDiameter.Retention.Intersection
import BabaiDiameter.Retention.Schreier

/-! Restricting a componentwise action to inner automorphisms on every simple factor. -/
set_option autoImplicit false
namespace BabaiDiameter.FactorAction
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}

open Retention
variable [Finite G] [Finite ι] [∀ i, Finite (T i)] {Z : ℝ}

theorem componentwise (g : Generating V S s X) (p : ⁅P,P⁆ = P) (l : P ≤ inner q)
    (big : 1 ≤ X) (sz : (Nat.card ι:ℝ) ≤ 2*X)
    (expensive : 6*X ≤ Z) (outer : ∀ i, 3*((inn (T i)).index:ℝ) ≤ Z)
    (h : ∀ i x, Route (q x) i i) : Hold V (64*X^3*(Z*s)) P (inner q) := by
  rw [inner_eq] at l ⊢
  have sn := g.pos
  refine intersection g p big sz (le_mul_of_one_le_left sn (by linarith : 1 ≤ Z))
    ((overhead_le sn big).trans (mul_le_mul_of_nonneg_right expensive sn)) (atCoord q) ?_
  intro i
  have u := l.trans (iInf_le (atCoord q) i)
  rw [coord_eq (h i)] at u ⊢
  refine ⟨_,inferInstance,u,le_rfl,(schreier _ g).mono ?_⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ sn
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (index_inner _))
    (by norm_num : (0:ℝ) ≤ 3)).trans (outer i)

omit [Finite ι] [∀ i, Finite (T i)] in
theorem return_normal [Fintype B]
    (g : Generating V S s X) (l : P ≤ B) (c : Hold (V.restrict B) r
      (P.subgroupOf B) (inner (q.comp B.subtype))) (rn : 0 ≤ r) :
    Hold V (overhead s X+r) P (inner q) := by
  obtain ⟨J,_,p,m,k⟩ := c
  exact normalize g (outside k) rn ((map_subgroupOf_eq_of_le l).ge.trans (map_mono p))
    (map_le_iff_le_comap.mpr m)

end BabaiDiameter.FactorAction
