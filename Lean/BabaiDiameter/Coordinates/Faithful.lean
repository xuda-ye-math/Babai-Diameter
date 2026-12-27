import BabaiDiameter.Coordinates.Fill

/-! Uniqueness of an inner coordinate on a centerless quotient. -/
set_option autoImplicit false
namespace BabaiDiameter.Coordinates
open Subgroup Finset
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H P ι : Type*} [Group G] [Group H] [Group P]
  {q : H →* MulAut P} {f : P →* G} {a b : H} {x y : G} {v u : P}
  {V : BallSystem H} {s t r X : ℝ}

variable {T : ι → Type*} [∀ i, Group (T i)] {i j : ι}
  {δ : H →* MulAut (∀ i, T i)} {w : ∀ i, T i}
variable [Finite ι] [∀ i, Finite (T i)]
variable {F : BallSystem (∀ i, T i)} {v₁ v₂ : ∀ i, T i}
  [∀ i, IsSimpleGroup (T i)]

omit [Finite ι] [∀ i, Finite (T i)] in
theorem center (na : ∀ i, ¬ IsMulCommutative (T i)) :
    Subgroup.center (∀ i, T i) = ⊥ := by
  rw [Subgroup.center_pi]
  apply bot_unique
  intro x p
  apply Subgroup.mem_bot.mpr
  funext i
  rw [Subgroup.mem_pi] at p
  have m := p i (Set.mem_univ _)
  rw [Sections.centerless (na i)] at m
  exact Subgroup.mem_bot.mp m

theorem faithful (h : Subgroup.center G = ⊥) : Function.Injective (MulAut.conj : G →* MulAut G) := by
  apply (MulAut.conj : G →* MulAut G).ker_eq_bot_iff.mp
  apply bot_unique
  intro x m
  rw [← h]
  apply Subgroup.mem_center_iff.mpr
  intro y
  have p : x*y*x⁻¹ = y := DFunLike.congr_fun (MonoidHom.mem_ker.mp m) y
  exact (mul_inv_eq_iff_eq_mul.mp p).symm

theorem Inner.unique (h : Subgroup.center G = ⊥) (onto : Function.Surjective f)
    (p : Inner q f a x) (r : Inner q f a y) : x = y := by
  apply faithful h
  apply MulEquiv.ext
  intro z
  obtain ⟨w,rfl⟩ := onto z
  exact (p w).symm.trans (r w)

theorem base_id [Finite P] (h : Subgroup.center P = ⊥) (B : BallSystem P) :
    (base B MulAut.conj).sets s = B.sets s := by
  ext x
  rw [mem]
  constructor
  · rintro ⟨y,p,q⟩
    exact (faithful h (inner_id.mp q)) ▸ p
  · exact fun m => ⟨x,m,inner_id.mpr rfl⟩

end BabaiDiameter.Coordinates
