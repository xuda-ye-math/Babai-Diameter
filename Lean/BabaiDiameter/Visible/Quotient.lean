import BabaiDiameter.Visible.Lifted

/-! The visible product and individual isolated factors as short local sections. -/
set_option autoImplicit false
namespace BabaiDiameter.Visible
open Subgroup FactorAction Coordinates Records Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G ι : Type*} [Group G] {V : BallSystem G} {s t r X L : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  (na : ∀ i, ¬ IsMulCommutative (T i))

variable [Group.IsSolvable q.ker]
include na

theorem embed {H : Type*} [Group H] (e : H →* (∀ i, T i)) (inj : Function.Injective e)
    (l : ∀ y, e y ∈ (base V q).sets r) : Lifted V r H := by
  apply lifted (φ:=q) (e:=MulAut.conj.comp e) ((Coordinates.faithful
    (Coordinates.center na)).comp inj)
  intro y
  obtain ⟨x,m,h⟩ := Coordinates.mem.mp (l y)
  exact ⟨x,m,inner_id.mp h⟩

variable [DecidableEq ι]

theorem factor (h : full V q r i) : Lifted V r (T i) :=
  embed na (MonoidHom.mulSingle T i) (Pi.mulSingle_injective i) h

theorem all_seen [Finite G] (q : G →* MulAut (∀ i, T i)) [Group.IsSolvable q.ker]
    (g : Generating V S s X) (sz : (Nat.card ι:ℝ) ≤ 2*X) (rn : 0 ≤ r) :
    Lifted V (2*X*(2*(2*X*s)+r)) (∀ i : seen na V q r, T i) := by
  apply embed (q:=q) na (Sections.extend (seen na V q r)) Sections.extend_injective
  intro y
  apply product na g sz rn
  rw [← Sections.range]
  exact ⟨y,rfl⟩

end BabaiDiameter.Visible
