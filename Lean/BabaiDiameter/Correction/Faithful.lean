import BabaiDiameter.Correction.Minimum
import BabaiDiameter.Foundations.Regular

/-! Correction of a separated model on any subgroup contained in its domain. -/
set_option autoImplicit false
namespace BabaiDiameter.Correction
open Matrix HS
open scoped Matrix.Norms.L2Operator
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I] {δ : ℝ}

theorem Almost.representation [Finite G] {f : G → Matrix I I ℂ} (p : Almost f δ)
    (small : δ ≤ 1/16) :
    ∃ ρ : UnitaryRep G I, ∀ x, (ρ x - f x).opNorm ≤ 4*δ := by
  obtain ⟨g,a,b⟩ := p.complete small
  have mul (x y : G) : g (x*y) = g x * g y :=
    sub_eq_zero.mp (opNorm_eq_zero.mp (le_antisymm (a.error x y) (opNorm_nonneg _)))
  have one : g 1 = 1 := by
    have t := congrArg (fun A => (g 1)ᴴ * A) (mul 1 1)
    rwa [one_mul,← Matrix.mul_assoc,a.left,Matrix.one_mul,eq_comm] at t
  have inv (x : G) : g x⁻¹ = (g x)ᴴ := by
    rw [← Matrix.one_mul (g x⁻¹),← a.left x,Matrix.mul_assoc,← mul,
      mul_inv_cancel,one,Matrix.mul_one]
  exact ⟨⟨g,one,mul,inv⟩,b⟩

theorem faithful [Finite G] {M : G → Matrix I I ℂ} {Ω : Finset G} {σ : ℝ}
    (p : LocalModel Ω δ M) (sep : Separated Ω σ M)
    (small : δ ≤ 1/16) (gap : 4*δ < σ)
    (D : Subgroup G) (inside : ∀ x ∈ D, x ∈ Ω) :
    ∃ ρ : UnitaryRep D I, Function.Injective ρ ∧ ∀ x : D, (ρ x - M x).opNorm ≤ 4*δ := by
  have a : Almost (fun x : D => M x) δ := {
    unitary x := p.unitary _ (inside _ x.2)
    error x y := p.approx _ (inside _ x.2) _ (inside _ y.2) (inside _ (D.mul_mem x.2 y.2)) }
  obtain ⟨ρ,b⟩ := a.representation small
  refine ⟨ρ,?_,b⟩
  let f : D →* Matrix I I ℂ := MonoidHom.ofClass ρ
  apply f.ker_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  change (x:G) = 1
  by_contra ne
  have t := sep _ (inside _ x.2) ne 1 norm_one
  have e : ρ x = 1 := MonoidHom.mem_ker.mp hx
  have c := b x
  rw [one_smul,opNorm_sub_comm,← e] at t
  exact (not_le.mpr gap) (t.trans c)

end BabaiDiameter.Correction
