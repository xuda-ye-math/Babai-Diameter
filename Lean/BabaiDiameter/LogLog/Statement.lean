import BabaiDiameter.LogLog.Scale
import BabaiDiameter.Classification.Statement
import BabaiDiameter.Classification.Transport

/-! The uniform log-log bound, with the constant fixed before the group and the alphabet. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup
universe u v

def DiameterAt (C : ℝ) (G : Type u) [Group G] : Prop :=
  ∀ S : Set G, closure S = ⊤ →
    ((SimpleGraph.mulCayley S).diam : ℝ) ≤ exp (C * height (scale (Nat.card G)))

def UniformAt (C : ℝ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    ¬ IsMulCommutative G → DiameterAt C G

def LogLogDiameter : Prop := ∃ C : ℝ, 0 < C ∧ UniformAt.{u} C

def LogLogTarget : Prop := TauCeti.ClassificationStatement.{0} → LogLogDiameter.{u}

def IndexedDiameter : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (i : TauCeti.ValidLieTypeIndex) [Finite i.Group] [IsSimpleGroup i.Group],
    ¬ IsMulCommutative i.Group → DiameterAt C i.Group

variable {G : Type u} [Group G] [Finite G] {H : Type v} [Group H] [Finite H] {C : ℝ}

theorem DiameterAt.pullback [Nontrivial G] [Nontrivial H]
    (e : G ≃* H) (h : DiameterAt C H) : DiameterAt C G := by
  intro S gen
  have a := h _ (map_generates e gen)
  rwa [diam_image e gen, ← Nat.card_congr e.toEquiv] at a

theorem DiameterAt.mono [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
    {D : ℝ} (cd : C ≤ D) (h : DiameterAt C G) : DiameterAt D G :=
  fun S hs => (h S hs).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right cd (height_pos (le_scale na)).le))

theorem diameter_iff_words [Nontrivial G] : DiameterAt C G ↔
    ∀ S : Set G, closure S = ⊤ → WordBound S (exp (C * height (scale (Nat.card G)))) :=
  forall_congr' fun _ => forall_congr' fun gen => diam_le_iff_words gen (exp_nonneg _)

theorem diameter_iff_log [Nontrivial G] : DiameterAt C G ↔
    ∀ S : Set G, closure S = ⊤ →
      log ((SimpleGraph.mulCayley S).diam : ℝ) ≤ C * log (scale (Nat.card G)) *
        log (log (scale (Nat.card G))) := by
  unfold DiameterAt height
  simp_rw [mul_assoc]
  exact forall_congr' fun _ => forall_congr' fun gen =>
    (log_le_iff_le_exp (diam_range gen).1).symm

theorem diameter_iff_power [IsSimpleGroup G] (na : ¬ IsMulCommutative G) :
    DiameterAt C G ↔ ∀ S : Set G, closure S = ⊤ →
      ((SimpleGraph.mulCayley S).diam : ℝ) ≤
        (scale (Nat.card G) : ℝ) ^ (C * log (log (scale (Nat.card G)))) := by
  rw [power_eq (le_scale na)]
  rfl

theorem exists_largest (G : Type u) [Group G] [Finite G] :
    ∃ S : Set G, closure S = ⊤ ∧
      ∀ T : Set G, closure T = ⊤ →
        (SimpleGraph.mulCayley T).diam ≤ (SimpleGraph.mulCayley S).diam := by
  classical
  let _ : Fintype G := Fintype.ofFinite _
  let A := Finset.univ.filter (fun T : Finset G => closure (T : Set G) = ⊤)
  have mem (T : Finset G) : T ∈ A ↔ closure (T : Set G) = ⊤ := by simp [A]
  have full : Finset.univ ∈ A := (mem _).mpr (by rw [Finset.coe_univ, Subgroup.closure_univ])
  obtain ⟨S,hS,h⟩ := Finset.exists_max_image A
    (fun T : Finset G => (SimpleGraph.mulCayley (T : Set G)).diam) ⟨_,full⟩
  refine ⟨S,(mem S).mp hS,?_⟩
  intro T gen
  obtain ⟨B,rfl⟩ := T.toFinite.exists_finset_coe
  exact h B ((mem B).mpr gen)

/-- Maximum undirected Cayley diameter over generating subsets, attained by construction. -/
noncomputable def maximumDiameter (G : Type u) [Group G] [Finite G] : ℕ :=
  (SimpleGraph.mulCayley (exists_largest G).choose).diam

theorem le_maximum {S : Set G} (gen : closure S = ⊤) :
    (SimpleGraph.mulCayley S).diam ≤ maximumDiameter G :=
  (exists_largest G).choose_spec.2 S gen

theorem maximum_attained (G : Type u) [Group G] [Finite G] :
    ∃ S : Set G, closure S = ⊤ ∧ (SimpleGraph.mulCayley S).diam = maximumDiameter G :=
  ⟨_,(exists_largest G).choose_spec.1,rfl⟩

theorem max_iff_forall {x : ℝ} : (maximumDiameter G : ℝ) ≤ x ↔
    ∀ S : Set G, closure S = ⊤ → ((SimpleGraph.mulCayley S).diam : ℝ) ≤ x :=
  ⟨fun h _ gen => (Nat.cast_le.mpr (le_maximum gen)).trans h,
    fun h => h _ (exists_largest G).choose_spec.1⟩

theorem uniform_iff_maximum : UniformAt.{u} C ↔
    ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G], ¬ IsMulCommutative G →
      (maximumDiameter G : ℝ) ≤
        (scale (Nat.card G) : ℝ) ^ (C * log (log (scale (Nat.card G)))) :=
  ⟨fun Gbound G _ _ _ na => max_iff_forall.mpr ((diameter_iff_power na).mp (Gbound G na)),
    fun h G _ _ _ na => (diameter_iff_power na).mpr (max_iff_forall.mp (h G na))⟩

end BabaiDiameter.LogLog
