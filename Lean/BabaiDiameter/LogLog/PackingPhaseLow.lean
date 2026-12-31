import BabaiDiameter.LogLog.PackingPhaseWords
import BabaiDiameter.LogLog.PackingPhaseCost

/-! For a fixed selected row, varying the group element gives another
family of approximate eigendirections. Coding a row as a whole avoids
rounding individual phases or choosing a second generating set of columns. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.PhaseRows
open Matrix Real Finset HS
open scoped Classical commutatorElement ComplexOrder

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {U : G →* Matrix I I ℂ} {S Q : Matrix I I ℂ} {k : ℝ} {a b : G} {z : ℂ}
variable {A B : Type} {Y : Finset G} {x : A → G} {z : B → G}
  {f : G → A → B → G} {ζ : G → ℂ}

structure Entries {G A B I : Type} [Group G] [Fintype I] [DecidableEq I]
    (U : G →* Matrix I I ℂ) (S : Matrix I I ℂ) (k : ℝ) (Y : Finset G)
    (x : A → G) (z : B → G) (f : G → A → B → G) (ζ : G → ℂ) : Prop where
  shape : (∀ y i j, f y i j = ⁅y,z j⁆) ∨ (∀ y i j, f y i j = ⁅y*x i*y⁻¹,z j⁆)
  central : ∀ y ∈ Y, ∀ i j, (∀ a, Commute (f y i j) (x a)) ∧
    (∀ b, Commute (f y i j) (z b)) ∧ ∀ g ∈ Y, Commute (f y i j) g
  comm : ∀ b, b ∈ Y ∨ b ∈ Set.range x ∨ b ∈ Set.range z → move U S b ≤ noise k
  phase : ∀ a, ‖ζ a‖ = 1
  err : ∀ y ∈ Y, ∀ i j, (U (f y i j)*S-ζ (f y i j) • S).frobeniusNorm ≤ noise k

namespace Entries
variable (e : Entries U S k Y x z f ζ) (h : Model U S Q k)
include e h

private theorem source (i : A) :
    ∃ a : G → G, ∀ y ∈ Y, move U S (a y) ≤ (gap k)^2 ∧
      ∀ j, f y i j = ⁅a y,z j⁆ ∧ Commute (f y i j) (a y) := by
  rcases e.shape with eq|eq
  · exact ⟨id,fun y hy => ⟨(e.comm y (.inl hy)).trans h.tiny,fun j =>
      ⟨eq y i j,(e.central y hy i j).2.2 y hy⟩⟩⟩
  · refine ⟨fun y => y*x i*y⁻¹,fun y hy => ⟨h.conjugate (e.comm y (.inl hy))
      (e.comm _ (.inr (.inl ⟨i,rfl⟩))),?_⟩⟩
    intro j
    have c := e.central y hy i j
    have cy := c.2.2 y hy
    exact ⟨eq y i j,(cy.mul_right (c.1 i)).mul_right cy.inv_right⟩

theorem vectors (i : A) : RowLimit Y (fun y j => ζ (f y i j)) (gap k) (Q.rank^2) := by
  obtain ⟨a,ha⟩ := e.source h i
  have saw (y : G) (hy : y ∈ Y) (j : B) : Seen U S k (a y) (z j) (ζ (f y i j)) := by
    refine ⟨e.phase _,(e.comm _ (.inr (.inr ⟨j,rfl⟩))).trans h.tiny,?_⟩
    have eq := (ha y hy).2 j
    rw [twist_eq h.uni (rearrange eq.1 eq.2 ((e.central _ hy i j).2.1 j))]
    exact (e.err y hy i j).trans h.tiny
  intro Z sub sep
  rw [← Fintype.card_coe]
  apply h.count (fun y : Z => a y) (fun y => (ha y (sub y.property)).1)
  intro y t ne
  obtain ⟨j,d⟩ := sep y y.property t t.property (fun e => ne (Subtype.ext e))
  exact ⟨z j,_,_,saw y (sub y.property) j,saw t (sub t.property) j,d⟩

variable [Fintype A]

private theorem observe (ac : (Fintype.card A:ℝ) ≤ k)
    (eq : ∀ y i j, f y i j = ⁅y*x i*y⁻¹,z j⁆)
    {y : G} (hy : y ∈ Y) (j : B) (F : Finset A) :
    Seen U S k (F.toList.map x).prod (y⁻¹*z j*y)
      (prodRow (fun u i l => ζ (f u i l)) F y j) := by
  have dy := e.comm y (.inl hy)
  have dz := e.comm (z j) (.inr (.inr ⟨j,rfl⟩))
  have cheap := h.conjugate ((h.inv y).trans_le dy) dz
  rw [inv_inv] at cheap
  apply h.subset ac x (fun i => f y i j) (fun i => ζ (f y i j)) cheap _
    (fun i l => (e.central y hy i j).1 l) (fun _ => e.phase _) (fun i => e.err y hy i j) F
  intro i
  have c := e.central y hy i j
  have cy := c.2.2 y hy
  exact rearrange (pull (eq y i j) cy) (c.1 i)
    ((cy.inv_right.mul_right (c.2.1 j)).mul_right cy)

theorem rank (rp : 0 < Q.rank) (ac : (Fintype.card A:ℝ) ≤ k)
    {R : Finset A} (sep : Separated Y (fun y i j => ζ (f y i j)) (gap k) R) :
    2^R.card ≤ 2*Q.rank^2 := by
  rcases e.shape with eq|eq
  · have few : R.card ≤ 1 := by
      by_contra! many
      obtain ⟨i,hi,l,hl,ne⟩ := one_lt_card.mp many
      obtain ⟨y,_,j,d⟩ := sep {i} (singleton_subset_iff.mpr hi)
        {l} (singleton_subset_iff.mpr hl) (by simpa using ne)
      simp [prodRow,eq] at d
      exact (gap_pos h.big).not_ge d
    have one : 1 ≤ Q.rank^2 := Nat.one_le_pow _ _ rp
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) few).trans
      (by simpa using Nat.mul_le_mul_left 2 one)
  · have cheap (F : R.powerset) : move U S (F.val.toList.map x).prod ≤ (gap k)^2 := by
      apply (h.cost x (fun i => e.comm _ (.inr (.inl ⟨i,rfl⟩))) _).trans
      rw [length_toList]
      exact enough h.big ((Nat.cast_le.mpr (card_le_univ _)).trans
        (ac.trans (by linarith only [base h.big])))
    have small : Fintype.card R.powerset ≤ Q.rank^2 := by
      refine h.count (fun F : R.powerset => (F.val.toList.map x).prod) cheap ?_
      intro F T ne
      obtain ⟨y,hy,j,d⟩ := sep _ (mem_powerset.mp F.property) _ (mem_powerset.mp T.property)
        (fun h => ne (Subtype.ext h))
      exact ⟨_,_,_,e.observe h ac eq hy j F,e.observe h ac eq hy j T,d⟩
    rw [Fintype.card_coe,card_powerset] at small
    omega

theorem low (ne : Y.Nonempty) (rp : 0 < Q.rank) (ac : (Fintype.card A:ℝ) ≤ k) :
    Records Y (fun y i j => ζ (f y i j)) k Q.rank := by
  let p := fun y i j => ζ (f y i j)
  obtain ⟨R,sep,best⟩ := maximal Y p (gap k)
  obtain ⟨C,ft,c,cost,near⟩ := encode p ne (gap_pos h.big) R (Q.rank^2) (fun i _ => e.vectors h i)
  exact ⟨C,ft,c,cost.trans (low_cost rp (e.rank h rp ac sep)),
    fun y hy t ht eq => determine h.big ac (fun _ _ _ => e.phase _) sep best hy ht
      (near y hy t ht eq)⟩

end Entries

end BabaiDiameter.LogLog.Packing.PhaseRows
