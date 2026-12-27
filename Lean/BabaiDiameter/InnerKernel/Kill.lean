import BabaiDiameter.InnerKernel.Product

/-! Removing the inner action at polynomial cost in the individual diameters. -/
set_option autoImplicit false
namespace BabaiDiameter.InnerKernel
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}
open FactorAction Retention
variable {δ : G →* MulAut H}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]

variable [Finite G]

theorem cut (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : inn (∀ i, T i) ≤ q.range) (g : Generating V S s X)
    (big : 1 ≤ X) (le : 1 ≤ t) (lim : ∀ i, Coordinates.Limit (T i) t)
    (l : P ≤ q.ker) (c : Hold V r P (inner q)) (rn : 0 ≤ r) :
    Hold V (3*(40000*X^7*t*r)) P q.ker := by
  obtain ⟨B,n,u,b,k⟩ := c
  let : Fintype B := Fintype.ofFinite _
  have cen := Coordinates.center na
  obtain ⟨p,e⟩ := exists_lift cen b
  have norm := normal cen h e
  have m := product na (restrict_gen k rn g.size) big le lim p
  rw [lift_ker cen e] at m
  have v := outside m
  rw [subgroupOf_map_subtype] at v
  exact ⟨_,inferInstance,le_inf l u,inf_le_left,v⟩

noncomputable def fee (X R Z t : ℝ) := 3*(40000*X^7*t*price X R Z)

variable {R Z : ℝ}
theorem fee_ge (big : 1 ≤ X) (le : 1 ≤ t) (e : 6*X ≤ R) (a : 6*X ≤ Z) :
    6*X ≤ fee X R Z t := by
  have l := price_ge big e a
  have z : 0 ≤ price X R Z := by linarith
  unfold fee
  linarith only [l,z,le_mul_of_one_le_left z (enlarge big le)]

universe u
theorem kill (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : OnSubgroups.{u} X Y R) {L : Type u} [Group L] [Finite L]
    {F : BallSystem L} {A : Finset L} {K : Subgroup L} [K.Normal]
    {α : L →* MulAut (∀ i, T i)} (inner_le : inn (∀ i, T i) ≤ α.range)
    (g : Generating F A s X) (p : ⁅K,K⁆ = K) (l : K ≤ α.ker)
    (big : 1 ≤ X) (sz : (Nat.card ι:ℝ) ≤ 2*X) (size : (Nat.card ι:ℝ) ≤ Y)
    (e : 6*X ≤ R) (a : 6*X ≤ Z) (outer : ∀ i, 3*((inn (T i)).index:ℝ) ≤ Z)
    (le : 1 ≤ t) (lim : ∀ i, Coordinates.Limit (T i) t) :
    Hold F (fee X R Z t*s) K α.ker := by
  have k := reduction na h g p (l.trans (kernel_le α)) big sz size e a outer
  have u : 0 ≤ price X R Z := by linarith only [big,price_ge big e a]
  exact (cut na inner_le g big le lim l k (mul_nonneg u g.pos)).mono (by apply le_of_eq; unfold fee; ring)

end BabaiDiameter.InnerKernel
