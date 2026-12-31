import BabaiDiameter.LogLog.PackingLayer
import BabaiDiameter.LogLog.PackingColumnsRecords
import BabaiDiameter.LogLog.OneNearChoice

/-! Translate a largest fiber back to the identity after each record.
The new table and all of its left differences stay in the same ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Finset
open scoped Classical commutatorElement
namespace Finish

variable {G : Type} [Group G] [Fintype G] {V : BallSystem G} {E : Finset G}
  {m : ℕ} {v s r L : ℝ}

def Conjugates (V : BallSystem G) (v r : ℝ) (m : ℕ) (L : ℝ) : Prop :=
  ∀ A : Finset G, 1 ∈ A → A.card ≤ m+1 → A ⊆ V.sets (4*r) →
      (∀ g ∈ V.sets (v/2), ∀ h ∈ V.sets (v/2), ∀ x ∈ A, ∀ y ∈ A,
        Commute (g*x*g⁻¹) (h*y*h⁻¹)) →
      Real.log (((V.sets 2).image (fun g (a : A) => g⁻¹*(a:G)*g)).card:ℝ) ≤ L

def Arrays (V : BallSystem G) (r : ℝ) (m : ℕ) (L : ℝ) : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B], Fintype.card A ≤ m+1 →
      Fintype.card B ≤ m+1 → ∀ Y : Finset G, Y.Nonempty → Y ⊆ V.sets 2 →
      ∀ (x : A → G) (z : B → G) (f : G → A → B → G),
        (∀ i, x i ∈ V.sets r) → (∀ j, z j ∈ V.sets r) →
        ((∀ y i j, f y i j = ⁅y,z j⁆) ∨ (∀ y i j, f y i j = ⁅y*x i*y⁻¹,z j⁆)) →
        (∀ y ∈ Y, ∀ i j, (∀ a, Commute (f y i j) (x a)) ∧
          (∀ b, Commute (f y i j) (z b)) ∧ ∀ g ∈ Y, Commute (f y i j) g) →
        Real.log ((Y.image f).card:ℝ) ≤ L

structure Pool (V : BallSystem G) (E : Finset G) : Prop where
  ne : E.Nonempty
  sub : E ⊆ V.sets 2
  pair : ∀ x ∈ E, ∀ y ∈ E, x⁻¹*y ∈ V.sets 2

omit [Fintype G] in
theorem Pool.refineFiber (d : Pool V E) {C : Type} [DecidableEq C] (p : G → C)
    (bound : log ((E.image p).card:ℝ) ≤ L) :
    ∃ Y : Finset G, Pool V Y ∧ 1 ∈ Y ∧ log (E.card:ℝ) ≤ log (Y.card:ℝ) + L ∧
      ∀ u ∈ Y, ∀ w ∈ Y, ∃ a ∈ E, ∃ b ∈ E, p a = p b ∧ u⁻¹*w = a⁻¹*b := by
  obtain ⟨D,sub,⟨c,hc⟩,cost,eq⟩ := Clusters.fiber E d.ne p
  let Y := D.image (fun a => c⁻¹*a)
  have unit : 1 ∈ Y := mem_image.mpr ⟨c,hc,inv_mul_cancel _⟩
  have card : Y.card = D.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  have rep (u : G) (hu : u ∈ Y) (w : G) (hw : w ∈ Y) :
      ∃ a ∈ E, ∃ b ∈ E, p a = p b ∧ u⁻¹*w = a⁻¹*b := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    exact ⟨a,sub ha,b,sub hb,eq a ha b hb,by group⟩
  refine ⟨Y,⟨⟨1,unit⟩,?_,?_⟩,unit,?_,rep⟩
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact d.pair c (sub hc) a (sub ha)
  · intro u hu w hw
    obtain ⟨a,ha,b,hb,_,e⟩ := rep u hu w hw
    exact e.symm ▸ d.pair a ha b hb
  · rw [card]
    exact cost.trans (add_le_add le_rfl bound)

theorem Pool.centralize (d : Pool V E) (lower : 2 ≤ r)
    (short : ShortChains (V.sets (10*r):Set G) m) (conj : Conjugates V v r m L)
    (S : Finset G) (sub : S ⊆ V.sets (4*r))
    (comm : ∀ g ∈ V.sets (v/2), ∀ h ∈ V.sets (v/2),
      ∀ x ∈ S, ∀ y ∈ S, Commute (g*x*g⁻¹) (h*y*h⁻¹)) :
    ∃ Y : Finset G, Pool V Y ∧ log (E.card:ℝ) ≤ log (Y.card:ℝ) + L ∧
      (∀ u ∈ Y, ∃ a ∈ E, ∃ b ∈ E, u = a⁻¹*b) ∧
      ∀ u ∈ Y, ∀ z ∈ S, Commute u z := by
  obtain ⟨T,ts,num,test⟩ := tests short
    (sub.trans (V.mono (by linarith only [lower] : 4*r ≤ 10*r)))
    (V.mono (by linarith only [lower] : 2 ≤ 10*r))
  let A := insert 1 T
  let q (g : G) (x : A) := g⁻¹*(x:G)*g
  let p (g : G) := q g⁻¹
  have cost : log (((V.sets 2).image q).card:ℝ) ≤ L := by
    refine conj A (mem_insert_self _ _) ((card_insert_le _ _).trans (by omega))
      (insert_subset (V.one (by linarith only [lower])) (ts.trans sub)) ?_
    intro g hg h hh x hx y hy
    rcases mem_insert.mp hx with rfl | hx
    · simpa only [mul_one,mul_inv_cancel] using Commute.one_left (h*y*h⁻¹)
    rcases mem_insert.mp hy with rfl | hy
    · simpa only [mul_one,mul_inv_cancel] using Commute.one_right (g*x*g⁻¹)
    exact comm g hg h hh x (ts hx) y (ts hy)
  have im : E.image p ⊆ (V.sets 2).image q := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨a⁻¹,V.inv (d.sub ha),rfl⟩
  obtain ⟨Y,pool,unit,le,rep⟩ := d.refineFiber p ((log_le_log
    (Nat.cast_pos.mpr (d.ne.image p).card_pos) (Nat.cast_le.mpr (card_le_card im))).trans cost)
  have lift (u : G) (hu : u ∈ Y) : ∃ a ∈ E, ∃ b ∈ E, p a = p b ∧ u = a⁻¹*b := by
    simpa only [inv_one,one_mul] using rep 1 unit u hu
  refine ⟨Y,pool,le,?_,?_⟩
  · intro u hu
    obtain ⟨a,ha,b,hb,_,e⟩ := lift u hu
    exact ⟨a,ha,b,hb,e⟩
  · intro u hu
    refine test u (pool.sub hu) ?_
    intro t ht
    obtain ⟨a,_,b,_,e,rfl⟩ := lift u hu
    have same := congrFun e (⟨t,mem_insert_of_mem ht⟩ : A)
    change (a⁻¹)⁻¹*t*a⁻¹ = (b⁻¹)⁻¹*t*b⁻¹ at same
    rw [inv_inv,inv_inv] at same
    exact OneNear.difference same

end Finish
end BabaiDiameter.LogLog.Packing
