import BabaiDiameter.InnerKernel.Identify
import BabaiDiameter.InnerKernel.Image

/-! Short generators of a kernel when the image is a normal subproduct. -/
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

theorem extend_gen (g : Generating V S s X) (l : s ≤ r) : Generating V S r X :=
  ⟨g.size,g.pos.trans l,g.short.trans (V.mono l),g.gen⟩

theorem size_quotient [Finite G] [Finite H] {p : G →* H}
    (h : Function.Surjective p) (sz : log (Nat.card G) ≤ X) :
    log (Nat.card H) ≤ X :=
  (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_surjective _ h))).trans sz

theorem enlarge (big : 1 ≤ X) (le : 1 ≤ t) :
    1 ≤ 40000*X^7*t :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ big)) le

variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]

theorem product [Finite G] (na : ∀ i, ¬ IsMulCommutative (T i))
    (g : Generating V S s X) (big : 1 ≤ X) (le : 1 ≤ t) (lim : ∀ i, Coordinates.Limit (T i) t)
    (p : G →* (∀ i, T i)) [p.range.Normal] :
    Controlled V (3*(40000*X^7*t*s)) p.ker := by
  let J := Sections.support p.range
  let e : p.range ≃* (∀ i : J, T i) :=
    (MulEquiv.subgroupCongr (Sections.normal (N:=p.range) na)).trans (Sections.identify T J).symm
  let r := e.toMonoidHom.comp p.rangeRestrict
  have sur : Function.Surjective r := e.surjective.comp p.rangeRestrict_surjective
  have eq : r.ker = p.ker := (MonoidHom.ker_comp_of_injective p.rangeRestrict
    e.toMonoidHom e.injective).trans p.ker_rangeRestrict
  rw [← eq]
  have l := enlarge big le
  exact (image_lift g sur (zero_le_one.trans l)
    (Coordinates.direct (T:=fun i : J => T i) (fun i => na i)
      (size_quotient sur g.size) big le (fun i => lim i))).controlled
      (extend_gen g (le_mul_of_one_le_left g.pos l))

end BabaiDiameter.InnerKernel
