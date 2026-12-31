import BabaiDiameter.LogLog.BridgeUnitaryChoice

/-! Frobenius estimates for a near-invariant subspace and its polar correction. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix
open scoped Classical ComplexOrder

namespace Compression
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A Q : Matrix J J ℂ} {W : Matrix J I ℂ}

omit [DecidableEq J] in
theorem leak (iso : Wᴴ*W = 1) (rangeW : W*Wᴴ = Q) (A : Matrix J J ℂ) :
    (A*W-W*(Wᴴ*A*W)).frobeniusNorm ≤ (Q*A-A*Q).frobeniusNorm := by
  have left : Q*W=W := by rw [←rangeW,Matrix.mul_assoc,iso,Matrix.mul_one]
  have h := (frobeniusNorm_mul_le_mul_opNorm (A*Q-Q*A) W).trans
    (mul_le_of_le_one_right (frobeniusNorm_nonneg _) (opNorm_le_one_of_isometry iso))
  have e : (A*Q-Q*A)*W = A*W-W*(Wᴴ*A*W) := by
    rw [Matrix.sub_mul,Matrix.mul_assoc A Q,left,←rangeW,Matrix.mul_assoc W Wᴴ A,
      Matrix.mul_assoc W]
  rw [e,frobeniusNorm_sub_comm (A*Q)] at h
  exact h

theorem defect (iso : Wᴴ*W = 1) (hA : A ∈ unitaryGroup J ℂ) :
    let T := Wᴴ*A*W
    (1-Tᴴ*T).frobeniusNorm ≤ (A*W-W*T).frobeniusNorm := by
  let T := Wᴴ*A*W
  have p : (A*W)ᴴ * (A*W) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Aᴴ A,
      show Aᴴ*A = 1 from mem_unitaryGroup_iff'.mp hA,Matrix.one_mul,iso]
  have b := (opNorm_conjTranspose (A*W)).trans_le (opNorm_le_one_of_isometry p)
  have h := (frobeniusNorm_mul_le_opNorm_mul (A*W)ᴴ (A*W-W*T)).trans
    (mul_le_of_le_one_left (frobeniusNorm_nonneg _) b)
  have s : (A*W)ᴴ*W=Tᴴ := by
    rw [show T = Wᴴ*A*W from rfl,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [Matrix.mul_sub,p,←Matrix.mul_assoc,s] at h
  exact h

theorem polar_close (iso : Wᴴ*W = 1) (rangeW : W*Wᴴ = Q) (hA : A ∈ unitaryGroup J ℂ)
    {M : Matrix I I ℂ} (hm : M ∈ unitaryGroup I ℂ)
    (fact : Wᴴ*A*W = M * ((Wᴴ*A*W)ᴴ*(Wᴴ*A*W)).sqrt) :
    (A*W-W*M).frobeniusNorm ≤ 2*(Q*A-A*Q).frobeniusNorm := by
  apply (frobeniusNorm_sub_le_add_sub _ (W*(Wᴴ*A*W)) _).trans
  rw [←Matrix.mul_sub,frobeniusNorm_isometry_mul iso,frobeniusNorm_sub_comm _ M,two_mul]
  have b := leak iso rangeW A
  exact add_le_add b (((polar_bound hm fact).trans (defect iso hA)).trans b)

omit [DecidableEq J] in
theorem phase_eq (iso : Wᴴ*W = 1) (rangeW : W*Wᴴ = Q) (A : Matrix J J ℂ) (ζ : ℂ) :
    (A*Q-ζ • Q).frobeniusNorm = (A*W-ζ • W).frobeniusNorm := by
  rw [←rangeW,←Matrix.mul_assoc,←Matrix.smul_mul,←Matrix.sub_mul,
    frobeniusNorm_mul_coisometry _ (show Wᴴ*(Wᴴ)ᴴ=1 by rw [conjTranspose_conjTranspose,iso])]

end Compression

end BabaiDiameter.LogLog.Bridge.Active
