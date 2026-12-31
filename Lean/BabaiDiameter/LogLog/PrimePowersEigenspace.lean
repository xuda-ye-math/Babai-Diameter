import BabaiDiameter.LogLog.PrimePowersScalar

/-! The image of the twisting character acts freely on each nonzero
eigenvalue. Its order times the corresponding multiplicity is bounded
by the dimension of the representation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.PrimePowers
open Module Module.End Subgroup

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

private theorem count_independent [FiniteDimensional K V] {ι : Type*}
    (f : ι → Submodule K V) (hf : iSupIndep f) {d : ℕ} (hd : ∀ i, d ≤ finrank K (f i))
    (s : Finset ι) : s.card * d ≤ finrank K ↥(s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have dis : Disjoint (f x) (s.sup f) := by
      rw [Finset.sup_eq_iSup]
      exact hf.disjoint_biSup (y:=(s : Set ι)) hx
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (f x) (s.sup f)
    rw [dis.eq_bot,finrank_bot,add_zero] at eq
    rw [Finset.card_insert_of_notMem hx, Finset.sup_insert, eq, Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add (hd x) ih

variable (ρ : G →* End K V) {x : G} {χ : G →* Kˣ}

theorem eigen_ne {μ : K} (h : (ρ x).eigenspace μ ≠ ⊥) : μ ≠ 0 := by
  obtain ⟨v,hv,ne⟩ := (Submodule.ne_bot_iff _).mp h
  have eq := mem_eigenspace_iff.mp hv
  rintro rfl
  rw [zero_smul,← map_zero (ρ x)] at eq
  exact ne (injective ρ x eq)

theorem eigen_proper {μ : K} (out : x ∉ scalar ρ) (h : μ ≠ 0) : (ρ x).eigenspace μ ≠ ⊤ := by
  intro eq
  apply out
  refine ⟨Units.mk0 μ h,fun v => ?_⟩
  have hv : v ∈ (ρ x).eigenspace μ := by rw [eq]; trivial
  exact mem_eigenspace_iff.mp hv

variable (tw : ∀ g v, ρ x (ρ g v) = (χ g : K) • ρ g (ρ x v))
include tw

theorem eigen_move (g : G) (μ : K) (v : V) (hv : v ∈ (ρ x).eigenspace μ) :
    ρ g v ∈ (ρ x).eigenspace ((χ g : K) * μ) := by
  rw [mem_eigenspace_iff,tw,mem_eigenspace_iff.mp hv,map_smul,mul_smul]

theorem eigen_rank [FiniteDimensional K V] [Finite G] {μ : K} (hμ : μ ≠ 0) :
    Nat.card χ.range * finrank K ((ρ x).eigenspace μ) ≤ finrank K V := by
  have : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  let _ : Fintype χ.range := Fintype.ofFinite _
  let θ : χ.range → K := fun c => (c.val : K) * μ
  have inj : Function.Injective θ := by
    intro u v h
    exact Subtype.ext (Units.ext (mul_right_cancel₀ hμ h))
  let E := (ρ x).eigenspace ∘ θ
  have hd (u : χ.range) : finrank K ((ρ x).eigenspace μ) ≤ finrank K (E u) := by
    obtain ⟨g,hg⟩ := u.property
    have h : ∀ v ∈ (ρ x).eigenspace μ, ρ g v ∈ E u := by
      unfold E θ
      rw [Function.comp_apply,← hg]
      exact eigen_move ρ tw g μ
    apply LinearMap.finrank_le_finrank_of_injective (f:=(ρ g).restrict h)
    intro a b e
    exact Subtype.ext (injective ρ g (congrArg Subtype.val e))
  have H := count_independent E ((ρ x).eigenspaces_iSupIndep.comp inj) hd Finset.univ
  rw [Finset.card_univ,← Nat.card_eq_fintype_card] at H
  exact H.trans (Submodule.finrank_le _)

theorem eigen_stable (μ : K) (g : χ.ker) (v : V) (hv : v ∈ (ρ x).eigenspace μ) :
    ρ g.val v ∈ (ρ x).eigenspace μ := by
  have a := eigen_move ρ tw g.val μ v hv
  rw [MonoidHom.mem_ker.mp g.property,Units.val_one,one_mul] at a
  exact a

def eigen_restriction (μ : K) : χ.ker →* End K ((ρ x).eigenspace μ) where
  toFun g := (ρ g.val).restrict (eigen_stable ρ tw μ g)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ρ (1:G) v.val = v.val
    rw [map_one,one_apply_eq_self]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ρ (g.val * h.val) v.val = ρ g.val (ρ h.val v.val)
    rw [map_mul,mul_apply_eq_comp]

end BabaiDiameter.LogLog.PrimePowers
