import BabaiDiameter.Exceptional.ZPower
import CFSG.LieType.Ree.SuzukiFrobeniusExponents
import CFSG.LieType.Ree.SuzukiBorelStructure

/-! In the Suzuki group a torus permutes the nonidentity central root elements transitively. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Blueprint CFSG.LieType.Ree

theorem sz_root [Finite K] {a : ℕ} (k : Nat.card K = 2^(2*a+1))
    (h : Sections.Degree (suzukiGroup a K) d) : Nat.card K ≤ 2*d^2+1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bij,_,_⟩ := suzuki_frobenius_exponents a K k
  apply weights (suzukiDElt a K) (suzukiSElt a K 0) _ _ (2^(a+1)+1) _ _ h
  · intro x y
    rw [suzukiSElt_mul k]
    simp only [mul_zero,add_zero]
  · intro x e
    rw [← suzukiSElt_zero_zero k] at e
    exact (suzukiSElt_inj.mp e).2
  · push_cast
    exact bij
  · intro u c
    rw [suzukiDElt_conj k,mul_zero]

theorem sz_growth (h : SuzukiModel G 2 f) : Growth G 1 (2^f) := by
  obtain ⟨_,a,_,K,_,_,rfl,k,⟨e⟩⟩ := h
  exact of_larger e k.ge (fun _ m => sz_root k m)

end BabaiDiameter.Exceptional
