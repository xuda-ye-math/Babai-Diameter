import BabaiDiameter.Coordinates.Single

/-! Filling an isolated simple factor from its inner coordinate action. -/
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
noncomputable abbrev point (V : BallSystem H) (δ : H →* MulAut (∀ i, T i)) (i : ι) :=
  balls V δ (Pi.evalMonoidHom T i)

omit [Finite ι] in
theorem at_point {z : T i} : z ∈ (point V δ i).sets s ↔
    ∃ a ∈ V.sets s, Inner δ (Pi.evalMonoidHom T i) a z := mem

theorem projected (p : w ∈ (base V δ).sets s) (i : ι) :
    w i ∈ (point V δ i).sets s :=
  project p _

theorem generates (gen : Subgroup.closure ((base V δ).sets s : Set (∀ i, T i)) = ⊤) (i : ι) :
    Subgroup.closure ((point V δ i).sets s : Set (T i)) = ⊤ := by
  classical
  exact generate gen (onto T i)

theorem fill [DecidableEq ι] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, ¬ IsMulCommutative (T i))
    (size : log (Nat.card (T i)) ≤ X) (big : 1 ≤ X) (sn : 0 ≤ s) (tn : 0 ≤ t)
    {z : T i} (nz : z ≠ 1) (m : Pi.mulSingle i z ∈ (base V δ).sets s)
    (l : ∀ y, y ∈ (point V δ i).sets t) :
    ∀ y : T i, Pi.mulSingle i y ∈ (base V δ).sets (33*X^2*(2*t+s)) := by
  have u (x : T i) : ∃ y ∈ (base V δ).sets (2*t+s), y ∈ (⊤ : Subgroup (∀ i, T i)) ∧
      MonoidHom.id (∀ i, T i) y = MonoidHom.mulSingle T i (x*z*x⁻¹) := by
    obtain ⟨a,p,q⟩ := at_point.mp (l x)
    exact ⟨_,rotate p m tn sn,Subgroup.mem_top _,q.single na z⟩
  intro y
  obtain ⟨g,a,_,b⟩ := Classes.cover (na i) size big nz (by positivity) u y
  exact (show g = Pi.mulSingle i y from b) ▸ a

end BabaiDiameter.Coordinates
