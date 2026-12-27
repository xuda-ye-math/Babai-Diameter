import BabaiDiameter.Constituent.Movement
import BabaiDiameter.Constituent.Kernel

/-! Extracting an irreducible constituent while retaining the projective quotient and the rank bound. -/
set_option autoImplicit false
namespace BabaiDiameter.Constituent
open Module Submodule OrbitSize Natural
variable {H K V G : Type} [Group H] [Field K] [AddCommGroup V] [Module K V] [Group G]
  {π : H →* G} {ρ : H →* (V ≃ₗ[K] V)}

theorem extract [FiniteDimensional K V] [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
    (onto : Function.Surjective π) (le : ρ.ker ≤ π.ker) (x : H) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (σ : H →* (W ≃ₗ[K] W)), σ.ker ≤ π.ker ∧ OrbitSize.Irreducible σ ∧
        finrank K W ≤ finrank K V ∧ Natural.weight σ x ≤ Natural.weight ρ x := by
  generalize eq : finrank K V = d
  induction d using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    by_cases irr : OrbitSize.Irreducible ρ
    · exact ⟨V,inferInstance,inferInstance,inferInstance,ρ,le,irr,eq.le,le_rfl⟩
    obtain ⟨U,nz,nt,st⟩ := proper irr
    rcases st.either na onto le with left | right
    · have lt := (Submodule.finrank_lt nt).trans_eq eq
      obtain ⟨W,a,m,f,σ,k,j,b,w⟩ := ih _ lt left rfl
      exact ⟨W,a,m,f,σ,k,j,b.trans lt.le,w.trans (st.sub_weight x)⟩
    · have lt : finrank K (V ⧸ U) < d := by
        have u : finrank K U ≠ 0 := mt Submodule.finrank_eq_zero.mp nz
        have := U.finrank_quotient_add_finrank
        omega
      obtain ⟨W,a,m,f,σ,k,j,b,w⟩ := ih _ lt right rfl
      exact ⟨W,a,m,f,σ,k,j,b.trans lt.le,w.trans (st.quot_weight x)⟩

end BabaiDiameter.Constituent
