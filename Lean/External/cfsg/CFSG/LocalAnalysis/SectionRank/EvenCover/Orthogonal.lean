module

public import CFSG.LieType.Steinberg.CentralExt.OrthogonalPerfect

public section

namespace CFSG.SectionRank.EvenCover

open CFSG.Assembly.LowTwoRank CFSG.LieType.Steinberg

section Omega

variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type} [Field K]
  {Q : QuadraticForm K (σ → K)} {Q₀ : (σ → K) → K}

theorem statedScalars_subgroupOf_statedOmega_eq_bot [CharP K 2] (hQ₀ : ⇑Q = Q₀)
    (hv : ∃ v, Q v ≠ 0) : (StatedScalars σ K).subgroupOf (StatedOmega Q₀) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hg
  have hmem : Matrix.GeneralLinearGroup.scalar σ c ∈ StatedOmega Q₀ := by
    rw [hc]
    exact g.2
  have hc1 : (c : K) = 1 :=
    CharTwo.sq_inj.1 (by rw [sq_eq_one_of_scalar_mem_statedOmega hQ₀ hv hmem, one_pow])
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [← hc]
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_scalar, hc1, map_one]
  rfl

end Omega

end CFSG.SectionRank.EvenCover
