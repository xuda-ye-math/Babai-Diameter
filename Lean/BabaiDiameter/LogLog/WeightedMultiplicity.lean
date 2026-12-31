import BabaiDiameter.Summands.Additivity

/-! For one of a family of commuting actions, select an irreducible constituent
and its multiplicity space. Every other action descends to that space by
postcomposition, preserving commutation and the absence of fixed vectors. -/
set_option autoImplicit false

noncomputable section
namespace BabaiDiameter.LogLog.Weighted
open Module UnitaryRep Finset
variable {G H V U : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U]

theorem constituent [Finite G] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) :
    ∃ (d : ℕ) (φ : UnitaryRep G (Fin d)), 0 < d ∧ φ.IsIrreducible ∧
      0 < finrank ℂ (φ.toRepresentation.IntertwiningMap ρ) ∧
      finrank ℂ (φ.toRepresentation.IntertwiningMap ρ) * d ≤ finrank ℂ V := by
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨σ,⟨e⟩⟩ := ρ.exists_unitaryRep
  obtain ⟨J,f,d,φ,hφ⟩ := UnitaryRep.exists_isCompleteFamily G
  obtain ⟨U,h⟩ := hφ.exists_isDecomposition σ (a:=fun j => multiplicity (φ j) σ) (fun _ => rfl)
  have dim : finrank ℂ V = ∑ j, multiplicity (φ j) σ * d j := by
    have t := Summands.dimensions h
    rw [Fintype.card_fin,Fintype.sum_sigma] at t
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using t
  have pos : 0 < finrank ℂ V := Module.finrank_pos
  obtain ⟨j,hj,ne⟩ := exists_ne_zero_of_sum_ne_zero (dim.symm.trans_ne pos.ne')
  have eq : finrank ℂ ((φ j).toRepresentation.IntertwiningMap ρ) = multiplicity (φ j) σ := by
    have : Invertible (Nat.card G : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [multiplicity_eq_finrank_intertwiningMap,← Nat.cast_inj (R:=ℂ),
      ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,Representation.char_iso e,
      Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  refine ⟨d j,φ j,Nat.pos_of_ne_zero (right_ne_zero_of_mul ne),hφ.isIrreducible j,?_⟩
  rw [eq]
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul ne),
    (single_le_sum (fun _ _ => Nat.zero_le _) hj).trans_eq dim.symm⟩

theorem nontrivial_constituent {d : ℕ} {φ : UnitaryRep G (Fin d)} {ρ : Representation ℂ G V}
    [FiniteDimensional ℂ V] (free : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (pos : 0 < finrank ℂ (φ.toRepresentation.IntertwiningMap ρ)) :
    ∃ g : G, φ g ≠ 1 := by
  have := Module.finrank_pos_iff.mp pos
  obtain ⟨f,nf⟩ := exists_ne (0 : φ.toRepresentation.IntertwiningMap ρ)
  by_contra! trivial
  apply nf
  apply DFunLike.ext
  intro v
  apply free
  intro g
  rw [← Representation.IntertwiningMap.isIntertwining,UnitaryRep.toRepresentation_apply,
    trivial,Matrix.one_mulVec]

def post (φ : Representation ℂ G U) (ρ : Representation ℂ G V) (τ : Representation ℂ H V)
    (comm : ∀ h g v, τ h (ρ g v) = ρ g (τ h v)) :
    Representation ℂ H (φ.IntertwiningMap ρ) where
  toFun h :=
    { toFun := fun f => ⟨(τ h).comp f.toLinearMap,by
        intro g
        apply LinearMap.ext
        intro u
        change τ h (f (φ g u)) = ρ g (τ h (f u))
        rw [Representation.IntertwiningMap.isIntertwining,comm]⟩
      map_add' := by
        intro a b
        apply DFunLike.ext
        intro u
        exact map_add (τ h) (a u) (b u)
      map_smul' := by
        intro c a
        apply DFunLike.ext
        intro u
        exact map_smul (τ h) c (a u) }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply DFunLike.ext
    intro u
    change τ 1 (f u) = f u
    rw [map_one,one_apply_eq_self]
  map_mul' := by
    intro h k
    apply LinearMap.ext
    intro f
    apply DFunLike.ext
    intro u
    change τ (h*k) (f u) = τ h (τ k (f u))
    rw [map_mul,mul_apply_eq_comp]

theorem post_apply {φ : Representation ℂ G U} {ρ : Representation ℂ G V}
    {τ : Representation ℂ H V} (comm : ∀ h g v, τ h (ρ g v) = ρ g (τ h v))
    (h : H) (f : φ.IntertwiningMap ρ) (u : U) :
    post φ ρ τ comm h f u = τ h (f u) := rfl

end BabaiDiameter.LogLog.Weighted
