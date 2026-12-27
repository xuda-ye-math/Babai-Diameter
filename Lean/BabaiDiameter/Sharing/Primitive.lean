import BabaiDiameter.Sharing.Complement

/-! The primitive step uses either an abelian supplement or a single transitive factor. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}
variable [Finite G] [∀ i, Finite (T i)]
variable [Finite ι] [∀ i, IsSimpleGroup (T i)]
  [δ.range.Normal] (na : ∀ i, ¬ IsMulCommutative (T i))
include na

omit [Finite ι] [Finite G] [∀ i, Finite (T i)] in
theorem factor_out (hi : i ∈ live δ A.normalCore) : ¬ (factor T i).comap δ ≤ A := by
  intro le
  obtain ⟨x,m⟩ := (live_iff.mp hi).1
  classical
  obtain ⟨y,e⟩ := coordinate (N:=δ.range) (na i) (show δ x ∈ δ.range from ⟨_,rfl⟩) m (δ x i)
  have a : y ∈ (factor T i).comap δ :=
    Subgroup.mem_comap.mpr (by rw [e]; exact inject_mem (Set.mem_singleton i) _)
  have k := (live_iff.mp hi).2 _ ((normal_le_normalCore.mpr le) a)
  rw [e,Pi.mulSingle_eq_same] at k
  exact m k

theorem primitive {l : ℕ} (endAt : Layers.term δ.ker l = ⊥)
    (nt : A ≠ ⊤) (max : ∀ D : Subgroup G, A < D → D = ⊤) :
    ((live δ A.normalCore).ncard:ℝ) ≤ 20 * log A.index^2 := by
  by_cases inside : δ.ker ≤ A
  · rcases (live δ A.normalCore).eq_empty_or_nonempty with e|⟨i,hi⟩
    · rw [e,Set.ncard_empty,Nat.cast_zero]
      positivity
    have gen := max (A ⊔ (factor T i).comap δ) (lt_of_le_not_ge le_sup_left
      (fun le => factor_out na hi (le_sup_right.trans le)))
    have b := complement na inside gen
    have low := Length.two (Primitive.two_index nt)
    have le : ((live δ A.normalCore).ncard:ℝ) ≤
        (((live δ A.normalCore) \ {i}).ncard:ℝ) + 1 := by
      exact_mod_cast (show (live δ A.normalCore).ncard ≤ ((live δ A.normalCore) \ {i}).ncard + 1
        from by have := Set.pred_ncard_le_ncard_sdiff_singleton (live δ A.normalCore) i; omega)
    nlinarith only [low,le,b]
  · by_contra no
    apply inside
    apply Layers.backward ((endAt.le).trans bot_le)
    intro j _ h
    by_contra m
    have gen := max (A ⊔ Layers.term δ.ker j)
      (lt_of_le_not_ge le_sup_left (fun a => m (le_sup_right.trans a)))
    exact no (abelian na nt gen h)

end BabaiDiameter.Sharing
