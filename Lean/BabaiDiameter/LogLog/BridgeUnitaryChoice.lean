import BabaiDiameter.LogLog.BridgeUnitaryPolar

/-! Choose the polar factors in inverse pairs, using a Hermitian sign on every singleton. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix
open scoped Classical ComplexOrder

namespace Compression
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

theorem unitary_adjoint {U : Matrix I I ℂ} (h : U ∈ unitaryGroup I ℂ) :
    Uᴴ ∈ unitaryGroup I ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  rw [star_eq_conjTranspose,conjTranspose_conjTranspose]
  exact mem_unitaryGroup_iff.mp h

theorem paired (T : G → Matrix I I ℂ) (adj : ∀ g, T g⁻¹ = (T g)ᴴ) :
    ∃ M : G → Matrix I I ℂ, (∀ g, M g ∈ unitaryGroup I ℂ) ∧
      (∀ g, M g⁻¹ = (M g)ᴴ) ∧ ∀ g, T g = M g * ((T g)ᴴ*T g).sqrt := by
  have invol (g : G) : ∃ U : Matrix I I ℂ, g = g⁻¹ →
      U ∈ unitaryGroup I ℂ ∧ Uᴴ = U ∧ T g = U*((T g)ᴴ*T g).sqrt := by
    by_cases eq : g = g⁻¹
    · have sa : (T g).IsHermitian := (adj g).symm.trans (congrArg T eq.symm)
      obtain ⟨U,hU⟩ := sign_factor sa
      exact ⟨U,fun _ => hU⟩
    · exact ⟨1,fun e => (eq e).elim⟩
  choose S hS using invol
  let e := Fintype.equivFin G
  let M := fun g : G => if g = g⁻¹ then S g else
    if e g < e g⁻¹ then polarUnitary (T g) else (polarUnitary (T g⁻¹))ᴴ
  refine ⟨M,?_,?_,?_⟩
  · intro g
    unfold M
    split
    · rename_i h
      exact (hS g h).1
    · split
      · exact polar_unitary _
      · exact unitary_adjoint (polar_unitary _)
  · intro g
    by_cases same : g = g⁻¹
    · rw [←same,show M g = S g by simp only [M,ite_eq_left same],(hS g same).2.1]
    unfold M
    rw [inv_inv,ite_eq_right (Ne.symm same),ite_eq_right same]
    rcases lt_or_gt_of_ne (e.injective.ne same) with lt|gt
    · rw [ite_eq_left lt,ite_eq_right (not_lt.mpr lt.le)]
    · rw [ite_eq_left gt,ite_eq_right (not_lt.mpr gt.le),conjTranspose_conjTranspose]
  · intro g
    unfold M
    split
    · rename_i h
      exact (hS g h).2.2
    · split
      · exact polar_factor _
      · have h := polar_adjoint_factor (T g⁻¹)
        rwa [←adj,inv_inv] at h

end Compression

end BabaiDiameter.LogLog.Bridge.Active
