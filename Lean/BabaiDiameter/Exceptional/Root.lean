import BabaiDiameter.Exceptional.Size
import BabaiDiameter.CrossDegree.Weights

/-! An additive root group and its diagonal action control the field cardinality. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

theorem root [Finite K] (z : K → G) (j : Kˣ → G)
    (add : ∀ a b, z (a+b) = z a * z b) (zero : z 0 = 1)
    (inj : Function.Injective z)
    (conj : ∀ u c, j u * z c * (j u)⁻¹ = z ((u:K)^2*c))
    (h : Sections.Degree G d) : Nat.card K ≤ 2*d^2+1 :=
  CrossDegree.power_weights (m:=2) h j z add (fun _ hx => inj (hx.trans zero.symm)) conj

theorem growth (r : ∀ d, Sections.Degree G d → q ≤ 2*d^2+1) : Growth G 1 q := by
  intro d pos h
  rw [pow_one]
  exact ((r _ h).trans (two_power pos)).trans (Nat.pow_le_pow_right (by positivity) (by decide))

theorem of_larger {T : Type} [Group T] (e : G ≃* T)
    (le : q ≤ n) (r : ∀ d, Sections.Degree T d → n ≤ 2*d^2+1) : Growth G 1 q :=
  growth (fun _ m => le.trans (r _ (m.equiv e.symm)))

end BabaiDiameter.Exceptional
