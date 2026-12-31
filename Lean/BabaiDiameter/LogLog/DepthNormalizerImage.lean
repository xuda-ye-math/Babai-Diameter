import BabaiDiameter.LogLog.DepthNormalizerBase

/-! Transfer the induction hypothesis through a common permutation
representation of a group containing both acting subgroups. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Normalizer
open Real Subgroup Equiv

variable {G : Type} [Group G] {V B D : Subgroup G}

theorem term_range {T : Type} [Group T] (f : V →* T) (m : ℕ) :
    Layers.term f.range m = ⊥ ↔ ∀ v : V, v.val ∈ Layers.term V m → f v = 1 := by
  rw [MonoidHom.range_eq_map,← Layers.map,Layers.top,Subgroup.map_eq_bot_iff,
    ← Layers.inside]
  constructor
  · intro ker v hv
    obtain ⟨u,hu,eq⟩ := mem_map.mp hv
    have same : u = v := Subtype.ext eq
    exact MonoidHom.mem_ker.mp (ker (same ▸ hu))
  · intro kill v hv
    exact MonoidHom.mem_ker.mpr (kill v (mem_map.mpr ⟨v,hv,rfl⟩))

private theorem normalize_range {T : Type} [Group T]
    (f : D →* T) (v : V ≤ D) (b : B ≤ D)
    (norm : B ≤ normalizer (V : Set G)) :
    (f.comp (inclusion b)).range ≤ normalizer ((f.comp (inclusion v)).range : Set T) := by
  rw [MonoidHom.range_comp,MonoidHom.range_comp,inclusion_range,inclusion_range]
  have h : B.subgroupOf D ≤ normalizer ((V.subgroupOf D) : Set D) :=
    (Subgroup.comap_mono (f := D.subtype) norm).trans (le_normalizer_comap D.subtype)
  exact (map_mono h).trans (le_normalizer_map f)

theorem transfer {T : Type} [Finite T] {l : ℕ} {P : ℝ} (ih : Statement P l)
    (v : V ≤ D) (b : B ≤ D) (norm : B ≤ normalizer (V : Set G))
    [Group.IsSolvable B] (f : D →* Perm T) (y : T)
    (trans : ∀ z : T, ∃ u : D, u.val ∈ V ∧ f u y = z)
    (fix : ∀ g : D, g.val ∈ B → f g y = y)
    (kill : ∀ u : D, u.val ∈ Layers.term V l → f u = 1)
    (size : (Nat.card T:ℝ) ≤ P) :
    ∀ g : D, g.val ∈ Layers.term B (depth P l) → f g = 1 := by
  let U := f.comp (inclusion v)
  let A := f.comp (inclusion b)
  have cover (z : T) : ∃ u ∈ U.range, u y = z := by
    obtain ⟨u,hu,e⟩ := trans z
    exact ⟨f u,⟨⟨u.val,hu⟩,rfl⟩,e⟩
  have fixed : ∀ g ∈ A.range, g y = y := by
    rintro _ ⟨g,rfl⟩
    exact fix (inclusion b g) g.property
  have sol : Group.IsSolvable A.range :=
    Group.isSolvable_of_surjective A.rangeRestrict_surjective
  have step := ih U.range A.range y cover (normalize_range f v b norm) fixed sol
    ((term_range U l).mpr fun g hg => kill (inclusion v g) hg) size
  exact fun g hg => (term_range A _).mp step ⟨g.val,Layers.le B _ hg⟩ hg

theorem norm_term (norm : B ≤ normalizer (V : Set G)) (l : ℕ) :
    B ≤ normalizer (Layers.term V l : Set G) := by
  intro g hg
  rw [mem_normalizer_iff_map_conj_eq,Layers.map,mem_normalizer_iff_map_conj_eq.mp (norm hg)]

end BabaiDiameter.LogLog.Depth.Normalizer
