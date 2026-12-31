import BabaiDiameter.LogLog.PackingTable

/-! Coordinate bounds for tuples over one short commuting alphabet. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Slender

variable {G X J Z : Type} [Group G] [Fintype J] [DecidableEq Z]

omit [Group G] in
theorem tuple (Y : Finset X) (yn : Y.Nonempty) (f : X → Z) (read : Z → J → G)
    (inj : Function.Injective read) (D : Finset G)
    (mem : ∀ y ∈ Y, ∀ i, read (f y) i ∈ D) :
    log ((Y.image f).card:ℝ) ≤ Fintype.card J * log (D.card:ℝ) := by
  have support (z : Y.image f) (i : J) : read z.val i ∈ D := by
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp z.property
    rw [← e]
    exact mem y hy i
  let code (z : Y.image f) (i : J) : D := ⟨read z.val i,support z i⟩
  have injective : Function.Injective code := by
    intro z z' e
    exact Subtype.ext (inj (funext fun i => congrArg Subtype.val (congrFun e i)))
  have h := Fintype.card_le_of_injective code injective
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at h
  have p := Finset.card_pos.mpr (yn.image f)
  have t := log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,log_pow] at t
  exact t

def Limit (V : BallSystem G) (r c : ℝ) : Prop :=
  ∀ D : Finset G, D.Nonempty → D ⊆ V.sets r →
    (∀ a ∈ D, ∀ b ∈ D, Commute a b) → log (D.card:ℝ) ≤ c

variable {V : BallSystem G} {r c : ℝ}

theorem Limit.count (limit : Limit V r c) (rp : 0 ≤ r)
    (Y : Finset X) (yn : Y.Nonempty) (f : X → Z) (read : Z → J → G)
    (inj : Function.Injective read) (D : Finset G) (sub : D ⊆ V.sets r)
    (comm : ∀ a ∈ D, ∀ b ∈ D, Commute a b)
    (mem : ∀ y ∈ Y, ∀ i, read (f y) i ∈ D) :
    log ((Y.image f).card:ℝ) ≤ Fintype.card J * c := by
  have h : log ((insert 1 D).card:ℝ) ≤ c := by
    refine limit _ (Finset.insert_nonempty _ _) (Finset.insert_subset (V.one rp) sub) ?_
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact Commute.one_left _
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact Commute.one_right _
    exact comm a ha b hb
  exact (tuple Y yn f read inj (insert 1 D)
    (fun y hy i => Finset.mem_insert_of_mem (mem y hy i))).trans
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

end Slender
end BabaiDiameter.LogLog.Packing
