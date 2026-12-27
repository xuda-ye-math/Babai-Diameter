import BabaiDiameter.CrossDegree.Weights
import BabaiDiameter.CrossDegree.Polarized
import Maroti.Linear.DegreeBoundHigher

/-! Cross-characteristic degrees for homomorphic images of special linear groups with scalar kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Matrix Maroti
open scoped commutatorElement
variable {K G : Type*} [Field K] [Finite K] [Group G] {n d : ℕ}

def DiagonalKernel (f : SpecialLinearGroup (Fin n) K →* G) : Prop :=
  ∀ x, f x = 1 → ∀ i j, i ≠ j → (x : Matrix (Fin n) (Fin n) K) i j = 0

theorem linear_two (h : Sections.Degree G d)
    (f : SpecialLinearGroup (Fin 2) K →* G) (ker : DiagonalKernel f) :
    Nat.card K ≤ 2*d^2 + 1 := by
  apply power_weights (m:=2) h (fun a => f (uMat2 0 * dMat2 a)) (fun z => f (uMat2 z))
  · intro a b
    rw [← map_mul,uMat2_mul]
  · intro a ha
    exact ker _ ha 0 1 (by decide)
  · intro a k
    rw [← map_inv,← map_mul,← map_mul,conj_uMat2]

theorem linear (h : Sections.Degree G d) (hn : 2 ≤ n)
    (f : SpecialLinearGroup (Fin n) K →* G) (ker : DiagonalKernel f) :
    Nat.card K ^ (n-2) ≤ d^2 := by
  let : NeZero n := ⟨by omega⟩
  rw [← card_mid_fun hn]
  apply polarized h (fun u : Mid n → K => f (qMat hn u 0 0))
    (fun v => f (qMat hn 0 v 0)) (fun z => f (qMat hn 0 0 z)) dotProduct
  · intro a b
    rw [← map_mul,qMat_mul]
    simp
  · intro a b
    rw [← map_mul,qMat_mul]
    simp
  · intro a ha
    simpa only [qMat_apply_firstIdx_lastIdx] using
      ker _ ha _ _ (firstIdx_ne_lastIdx hn)
  · intro u v
    rw [commutatorElement_def,← map_inv,← map_inv,← map_mul,← map_mul,← map_mul,
      qMat_conj]
    apply congrArg f
    rw [mul_inv_eq_iff_eq_mul,qMat_mul]
    simp
  · intro v nv s
    obtain ⟨i,ne⟩ := Function.ne_iff.mp nv
    change v i ≠ 0 at ne
    exact ⟨Pi.single i (s/v i),by rw [single_dotProduct,div_mul_cancel₀ _ ne]⟩

end BabaiDiameter.CrossDegree
