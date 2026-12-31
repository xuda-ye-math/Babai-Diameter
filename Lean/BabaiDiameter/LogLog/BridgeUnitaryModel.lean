import BabaiDiameter.LogLog.BridgeUnitaryCorner

/-! Unitary compression on a symmetric domain with no restriction on its absolute error. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix
open scoped Classical ComplexOrder

namespace Compression
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A Q : Matrix J J ℂ} {W : Matrix J I ℂ}

variable {G : Type} [Group G] [Fintype G] {U : G →* Matrix J J ℂ}

theorem model [Nonempty I] (iso : Wᴴ*W = 1) (rangeW : W*Wᴴ = Q)
    (uni : ∀ g, U g ∈ unitaryGroup J ℂ) {Ω : Finset G}
    (one : 1 ∈ Ω) (inv : ∀ g ∈ Ω, g⁻¹ ∈ Ω) :
    ∃ M : G → Matrix I I ℂ, LocalModel Ω 3 M ∧
      ∀ g, (U g*W-W*M g).frobeniusNorm ≤ 2*(Q*U g-U g*Q).frobeniusNorm := by
  let T := fun g : G => Wᴴ*U g*W
  have adj (g : G) : T g⁻¹ = (T g)ᴴ := by
    unfold T
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      Quantum.Plateau.unit_inv uni,Matrix.mul_assoc]
  have id : T 1 = 1 := by
    unfold T
    rw [map_one,Matrix.mul_one,iso]
  obtain ⟨M,unit,star,fact⟩ := paired T adj
  have u (g : G) := opNorm_le_one_of_unitary (unit g)
  refine ⟨M,⟨inferInstance,by norm_num,one,inv,fun g _ => unit g,?_,fun g _ => star g,?_⟩,
    fun g => polar_close iso rangeW (uni g) (unit g) (fact g)⟩
  · have h := fact 1
    rwa [id,conjTranspose_one,Matrix.one_mul,Matrix.sqrt_one,Matrix.mul_one,eq_comm] at h
  · intro g _ h _ _
    apply (opNorm_sub_le _ _).trans
    have prod := (opNorm_mul_le_left (M g) (u h)).trans (u g)
    linarith only [u (g*h),prod]

theorem motion_cap (iso : Wᴴ*W = 1) (uni : A ∈ unitaryGroup J ℂ) :
    (A*W-W).frobeniusNorm ≤ 2*√(Fintype.card I) := by
  have b := frobeniusNorm_isometry_mul iso (1 : Matrix I I ℂ)
  rw [Matrix.mul_one,frobeniusNorm_one] at b
  apply (frobeniusNorm_sub_le _ _).trans
  rw [frobeniusNorm_isometry_mul (mem_unitaryGroup_iff'.mp uni),b,two_mul]

end Compression

end BabaiDiameter.LogLog.Bridge.Active
