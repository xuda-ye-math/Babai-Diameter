import BabaiDiameter.Posterior.Diffuse
import BabaiDiameter.Posterior.Observation

/-! Single and double observations with a common uniform sample. -/
set_option autoImplicit false
namespace BabaiDiameter.Posterior
open Conjugacy Finset
variable {G β γ : Type*} [Group G] {C : Finset G} {p q : ℝ}

def obs (k : G) (a : G × G) := a.2*k*a.1⁻¹

def obs₂ (k l : G) (a : G × G × G) :=
  (a.2.1*k*a.1⁻¹,a.2.2*l*a.1⁻¹)

theorem obs_inj (k : G) (a b : G × G) (eq : obs k a = obs k b)
    (fst : a.1 = b.1) : a = b := by
  unfold obs at eq
  rw [fst] at eq
  exact Prod.ext fst (mul_right_cancel (mul_right_cancel eq))

theorem obs₂_inj (k l : G) (a b : G × G × G) (eq : obs₂ k l a = obs₂ k l b)
    (fst : a.1 = b.1) : a = b := by
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  rw [fst] at e f
  exact Prod.ext fst (Prod.ext (mul_right_cancel (mul_right_cancel e))
    (mul_right_cancel (mul_right_cancel f)))

omit [Group G] in
theorem reveal {μ : Law G} {ν : Law β} {Z : G × β → γ} {S : Finset γ}
    (u : Diffuse μ p) (v : Diffuse ν q)
    (inj : ∀ a b, Z a = Z b → a.1 = b.1 → a = b)
    (range : ∀ a ∈ μ.support, ∀ b ∈ ν.support, Z (a,b) ∈ S) :
    ((μ.prod ν).map Z).ex (fun z => collision (samples (μ.prod ν) Prod.fst Z z)) ≤
      S.card*(p*q) := by
  refine collision_bound _ _ _ inj (fun a _ => u.prod v a) ?_
  exact fun a ha => range _ (Law.mem_support_prod.mp ha).1 _ (Law.mem_support_prod.mp ha).2

theorem one_shift {μ ν : Law G} {k : G} (u : Diffuse μ p) (v : Diffuse ν q)
    (range : ∀ a ∈ μ.support, ∀ b ∈ ν.support, b*k*a⁻¹ ∈ C) :
    ((μ.prod ν).map (obs k)).ex
      (fun z => collision (samples (μ.prod ν) Prod.fst (obs k) z)) ≤
      C.card*(p*q) := reveal u v (obs_inj k) range

theorem two_shifts {μ ν ρ : Law G} {k l : G} (u : Diffuse μ p) (v : Diffuse ν q)
    (w : Diffuse ρ q)
    (left : ∀ a ∈ μ.support, ∀ b ∈ ν.support, b*k*a⁻¹ ∈ C)
    (right : ∀ a ∈ μ.support, ∀ b ∈ ρ.support, b*l*a⁻¹ ∈ C) :
    ((μ.prod (ν.prod ρ)).map (obs₂ k l)).ex
      (fun z => collision (samples (μ.prod (ν.prod ρ)) Prod.fst (obs₂ k l) z)) ≤
      (C.card:ℝ)^2*(p*(q*q)) := by
  have e := reveal (S := C ×ˢ C) u (v.prod w) (obs₂_inj k l)
    (fun a ha b hb => mem_product.mpr ⟨left _ ha _ (Law.mem_support_prod.mp hb).1,
      right _ ha _ (Law.mem_support_prod.mp hb).2⟩)
  simpa only [card_product,Nat.cast_mul,sq] using e

omit [Group G] in
theorem sample_first {μ : Law G} {ν : Law β} {Z : G × β → γ} {z : γ}
    (hz : z ∈ ((μ.prod ν).map Z).support) :
    (samples (μ.prod ν) Prod.fst Z z).support ⊆ μ.support := by
  intro a ha
  obtain ⟨b,hb,_,rfl⟩ := sample_support _ _ _ _ hz ha
  exact (Law.mem_support_prod.mp hb).1

end BabaiDiameter.Posterior
