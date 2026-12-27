import BabaiDiameter.FactorAction.Componentwise
import BabaiDiameter.Retention.Actions

/-! Reduction to a permutation action and bounds for the indices of inner automorphisms. -/
set_option autoImplicit false
namespace BabaiDiameter.FactorAction
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}

open Retention
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] {Z R : ℝ}

noncomputable def price (X R Z : ℝ) := 6*X+64*X^3*(Z*(64*X^3*R))

theorem price_ge (big : 1 ≤ X) (e : 6*X ≤ R) (a : 6*X ≤ Z) : 6*X ≤ price X R Z := by
  have : 0 ≤ R := by linarith
  have : 0 ≤ Z := by linarith
  exact le_add_of_nonneg_right (by positivity)

universe u
theorem reduction (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : OnSubgroups.{u} X Y R) {L : Type u} [Group L] [Finite L]
    {F : BallSystem L} {A : Finset L} {K : Subgroup L} [K.Normal]
    {δ : L →* MulAut (∀ i, T i)}
    (g : Generating F A s X) (p : ⁅K,K⁆ = K) (l : K ≤ inner δ)
    (big : 1 ≤ X) (sz : (Nat.card ι:ℝ) ≤ 2*X) (size : (Nat.card ι:ℝ) ≤ Y)
    (e : 6*X ≤ R) (a : 6*X ≤ Z) (outer : ∀ i, 3*((inn (T i)).index:ℝ) ≤ Z) :
    Hold F (price X R Z*s) K (inner δ) := by
  have u : K ≤ ((permutation na).comp δ).ker :=
    fun _ hx => inner_fixed na (show δ _ ∈ inn _ from l hx)
  obtain ⟨W,n,d,c,k⟩ := apply_perm h big e g p _ u size sz
  let : Fintype W := Fintype.ofFinite _
  have sn := g.pos
  have rp : 0 ≤ R := by linarith
  have zp : 0 ≤ Z := by linarith
  have w (i : ι) (x : W) : Route ((δ.comp W.subtype) x) i i := by
    apply (fixed_iff na).mp
    exact congrArg (fun f : Equiv.Perm ι => f i) (MonoidHom.mem_ker.mp (c x.property))
  have m : K.subgroupOf W ≤ inner (δ.comp W.subtype) := fun _ hx => l hx
  have v := componentwise (restrict_gen k (by positivity) g.size)
    (restrict_perfect d p) m big sz a outer w
  apply (return_normal g d v (by positivity)).mono
  unfold price
  linarith only [overhead_le sn big]

end BabaiDiameter.FactorAction
