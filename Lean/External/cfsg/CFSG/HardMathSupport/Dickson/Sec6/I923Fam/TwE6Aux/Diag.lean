module

public import CFSG.RankThree.PartOne.TCX.Tri.TorusCentral
public import CFSG.HardMathSupport.Lang.Coordinator.OuterFixedOrderTwistedE6Diag

public section

namespace CFSG.HardMathSupport.Dickson.Sec6.I923

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.Timmesfeld.ExceptionalOrders CFSG.ClassicalInvolution
  CFSG.ComponentClassification.OuterAutomorphisms CFSG.HardMathSupport.Lang.Coordinator
  CFSG.RankThree.PartOne.TCX.Tri
open Subgroup

section TwDiag


variable {K : Type} [Field K] [Finite K] (σ : K ≃+* K)

abbrev TwM := (a : Fin TwistTag.E6.foldedTag.rank) → (orbitField TwistTag.E6 K σ.toRingHom a)ˣ

@[expose] noncomputable def twCompatHom : TwM σ →* (Fin Tag.E6.rank → Kˣ) where
  toFun u := compatDiag TwistTag.E6 σ.toRingHom u
  map_one' := compatDiag_one
  map_mul' := compatDiag_mul

@[expose] def twS : Subgroup (Fin Tag.E6.rank → Kˣ) :=
  compatSubgroup (t := TwistTag.E6) σ.toRingHom

@[expose] def twZ : (Fin Tag.E6.rank → Kˣ) →* (Fin Tag.E6.rank → Kˣ) :=
  zpowMatrix (G := Kˣ) Tag.E6.cartan

omit [Finite K] in
theorem twCompatHom_mem (u : TwM σ) : twCompatHom σ u ∈ twS σ := fun i => compatDiag_perm u i

@[expose] noncomputable def twCompatHomS : TwM σ →* ↥(twS σ) :=
  (twCompatHom σ).codRestrict (twS σ) (twCompatHom_mem σ)

omit [Finite K] in
theorem twCompatHomS_surjective : Function.Surjective (twCompatHomS σ) := by
  rintro ⟨b, hb⟩
  obtain ⟨u, hu⟩ := exists_compatDiag_eq (t := TwistTag.E6) (σ := σ.toRingHom) hb
  exact ⟨u, Subtype.ext hu⟩

@[expose] noncomputable def twIm : Subgroup (TwM σ) := ((twS σ).map (twZ)).comap (twCompatHom σ)

theorem twIm_index {q : ℕ} (hK : Nat.card K = q ^ 2) (hσ : ∀ c, σ c = c ^ q) :
    (twIm σ).index = Nat.gcd 3 (q + 1) := by
  classical
  have hσ' : ∀ c, σ.toRingHom c = c ^ q := hσ
  set S := twS σ with hS
  let g : ↥S →* ↥S := ((twZ (K := K)).domRestrict S).codRestrict S
    (fun x => zpowMatrix_cartan_mem_compatSubgroup x.2)
  have hrange : g.range = ((S.map (twZ (K := K))).subgroupOf S) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have hIm : twIm σ = ((S.map (twZ (K := K))).subgroupOf S).comap (twCompatHomS σ) := rfl
  have hidx : (twIm σ).index = ((S.map (twZ (K := K))).subgroupOf S).index := by
    rw [hIm]
    exact Subgroup.index_comap_of_surjective _ (twCompatHomS_surjective σ)
  rw [hidx, ← hrange]
  have h1 := Subgroup.card_ker_mul_card_range g
  have h2 := Subgroup.card_mul_index g.range
  have hpos : 0 < Nat.card g.range := Nat.card_pos
  have h3 : g.range.index = Nat.card g.ker := by
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    rw [h2, mul_comm, h1]
  rw [h3]
  have h4 : g.ker = ((S ⊓ (twZ (K := K)).ker).subgroupOf S) := by
    ext x
    constructor
    · intro hx
      have hx' : twZ (K := K) (x : Fin Tag.E6.rank → Kˣ) = 1 := congrArg Subtype.val hx
      exact ⟨x.2, hx'⟩
    · intro hx
      exact Subtype.ext hx.2
  rw [h4, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left :
    S ⊓ (twZ (K := K)).ker ≤ S)).toEquiv]
  exact card_compat_inf_ker_E6_of_card hK hσ'

omit [Finite K] in
theorem compatDiagAutHom_mem_inner_of_mem_twIm {u : TwM σ} (hu : u ∈ twIm σ) :
    compatDiagAutHom TwistTag.E6 K σ.toRingHom u ∈ twistedE6Inn K σ := by
  obtain ⟨c, hc, hcb⟩ := hu
  have hT : (torusCoordHom TwistTag.E6.tag K c : ModGL TwistTag.E6.tag K) ∈
      compatTorus (t := TwistTag.E6) σ.toRingHom :=
    (mem_compatTorus σ.toRingHom).2 ⟨c, hc, rfl⟩
  have h := compatTorus_le_graphFixedRootGroup (t := TwistTag.E6) (K := K) σ.toRingHom hT
  rw [torusCoordHom_eq_rootDiagUnit (τ := TwistTag.E6.tag) (K := K) c] at h
  have hcb' : zpowMatrix (G := Kˣ) TwistTag.E6.tag.cartan c = compatDiag TwistTag.E6 σ.toRingHom u :=
    hcb
  rw [hcb'] at h
  refine ⟨⟨_, h⟩, ?_⟩
  refine MulEquiv.ext fun g => Subtype.ext ?_
  rw [coe_compatDiagAutHom]
  simp only [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]

end TwDiag

end CFSG.HardMathSupport.Dickson.Sec6.I923
