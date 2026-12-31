import BabaiDiameter.LogLog.PackingArrayBundle

/-! The commuting family of entries of a central commutator array. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

structure Table {G A B : Type} [Group G] (V : BallSystem G) (T r : ℝ) (Y : Finset G)
    (x : A → G) (z : B → G) (f : G → A → B → G) : Prop where
  rp : 2 ≤ r
  fit : 20*r ≤ T
  sub : Y ⊆ V.sets 2
  xm : ∀ i, x i ∈ V.sets r
  zm : ∀ j, z j ∈ V.sets r
  shape : (∀ y i j, f y i j = ⁅y,z j⁆) ∨ (∀ y i j, f y i j = ⁅y*x i*y⁻¹,z j⁆)
  central : ∀ y ∈ Y, ∀ i j, (∀ a, Commute (f y i j) (x a)) ∧
    (∀ b, Commute (f y i j) (z b)) ∧ ∀ g ∈ Y, Commute (f y i j) g

def entries {G A B : Type} [Fintype A] [Fintype B] (Y : Finset G) (f : G → A → B → G) :=
  (Y.biUnion fun y => Finset.univ.image fun p : A × B => f y p.1 p.2)

variable {G A B : Type} [Group G] [Fintype A] [Fintype B] {Y : Finset G}
    {x : A → G} {z : B → G} {f : G → A → B → G} {V : BallSystem G} {T r : ℝ}

omit [Group G] in
theorem mem_entries {u : G} : u ∈ entries Y f ↔ ∃ y ∈ Y, ∃ i j, f y i j = u := by
  simp [entries]

omit [Group G] in
theorem entry {y : G} (hy : y ∈ Y) (i : A) (j : B) : f y i j ∈ entries Y f :=
  mem_entries.mpr ⟨y,hy,i,j,rfl⟩

namespace Table
variable (h : Table V T r Y x z f)
include h

theorem short : entries Y f ⊆ V.sets (8*r) := by
  intro u hu
  obtain ⟨y,hy,i,j,rfl⟩ := mem_entries.mp hu
  have rp := h.rp
  have rn : 0 ≤ r := by linarith only [rp]
  rcases h.shape with eq|eq
  · rw [eq]
    exact V.mono (by linarith only [rp] : 2*2+2*r ≤ 8*r)
      (V.commutator (by norm_num) rn (h.sub hy) (h.zm j))
  · rw [eq]
    exact V.mono (by linarith only [rp] : 2*(2*2+r)+2*r ≤ 8*r)
      (V.commutator (by positivity) rn (V.conjugate (by norm_num) rn (h.sub hy) (h.xm i))
        (h.zm j))

theorem subT : entries Y f ⊆ V.sets T :=
  h.short.trans (V.mono (by linarith only [h.fit,h.rp]))

theorem diff : ∀ u ∈ entries Y f, ∀ v ∈ entries Y f, u⁻¹*v ∈ V.sets T := by
  intro u hu v hv
  have p : 0 ≤ 8*r := by linarith only [h.rp]
  exact V.mono (by linarith only [h.rp,h.fit] : 8*r+8*r ≤ T)
    (V.diff p p (h.short hu) (h.short hv))

theorem comm : ∀ u ∈ entries Y f, ∀ v ∈ entries Y f, Commute u v := by
  intro u hu v hv
  obtain ⟨y,hy,i,j,rfl⟩ := mem_entries.mp hu
  obtain ⟨a,ha,b,c,rfl⟩ := mem_entries.mp hv
  have t := h.central y hy i j
  have p := t.2.2 a ha
  have q := (p.mul_right (t.1 b)).mul_right p.inv_right
  rcases h.shape with eq|eq
  · rw [eq a]
    exact (Ladder.commute p.symm (t.2.1 c).symm).symm
  · rw [eq a]
    exact (Ladder.commute q.symm (t.2.1 c).symm).symm

theorem local_test (u : G) (hu : u ∈ Y ∨ u ∈ Set.range x ∨ u ∈ Set.range z) :
    u ∈ V.sets T ∧ ∀ a ∈ entries Y f, Commute u a := by
  constructor
  · have cap : r ≤ T := by linarith only [h.rp,h.fit]
    rcases hu with hu | ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact V.mono (h.rp.trans cap) (h.sub hu)
    · exact V.mono cap (h.xm i)
    exact V.mono cap (h.zm j)
  · intro a ha
    obtain ⟨y,hy,i,j,rfl⟩ := mem_entries.mp ha
    have p := h.central y hy i j
    rcases hu with hu | ⟨u,rfl⟩ | ⟨u,rfl⟩
    · exact (p.2.2 _ hu).symm
    · exact (p.1 _).symm
    exact (p.2.1 _).symm

end Table

end BabaiDiameter.LogLog.Packing.Spectral
