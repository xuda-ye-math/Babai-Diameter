import BabaiDiameter.TestingRows.Paired

/-! Encoding a permutation or an automorphism by short elements of one abelian group. -/
set_option autoImplicit false
namespace BabaiDiameter.TestingRows
open Phases Blocks Columns Selection Finset
open scoped commutatorElement
open Real (log log_le_log log_pow log_mul log_nonneg log_le_sub_one_of_pos)
variable {I J G H α : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]
variable {b : Fin (depth Y) → G}
variable (w : Common V s Y D χ T R) (h : Setting V s Y D M e π χ)

def Record (V : BallSystem G) (s Y : ℝ) (L : Subgroup G) (P : G → Prop)
    (f : G → α) (K : Type*) : Prop :=
  ∃ a : G → K → G, (∀ x, P x → ∀ i, a x i ∈ L ∧ Within V s Y 120 (a x i)) ∧
    ∀ x, P x → ∀ y, P y → a x = a y → f x = f y

include h

theorem permutations [D.Normal] (r : Probes V s Y (axis D) π) :
    Record V s Y (axis D) (Within V s Y 10) π (Fin (depth Y)) := by
  obtain ⟨a,m,q⟩ := r
  refine ⟨fun x i => x*a i*x⁻¹,fun x p i => ⟨Subgroup.Normal.conj_mem _ (m i).1 x,
    h.chart.conj p (m i).2 (by decide) (by decide)⟩,fun x p y t eq => ?_⟩
  have u := h.toSystem.toAction
  have l := h.chart.mono p (by decide : 10 ≤ 90)
  have v := h.chart.mono t (by decide : 10 ≤ 90)
  have n := h.chart.mul (V.inv p) t (by decide : 10 < 90) (by decide)
  apply inv_mul_eq_one.mp
  rw [← u.inv l,← u.mul (V.inv l) v n]
  apply q _ n
  intro i
  have e : x*a i*x⁻¹ = y*a i*y⁻¹ := congrFun eq i
  calc
    _ = x⁻¹*(x*a i*x⁻¹)*y := by group
    _ = _ := by rw [e]; group

theorem automorphisms [D.Normal] (t : Samples V s Y D π χ T b) :
    Record V s Y (axis D) (Fixed V s Y π 50) (w.action h)
      (Fin (depth Y) × Fin (depth Y)) := by
  refine ⟨fun x i => ⁅x*b i.1*x⁻¹,b i.2⁆,fun x p i => ?_,fun x p y q e =>
    automorphism w h t p q (fun a c => congrFun e (a,c))⟩
  have m := t.short i.1
  have l := t.admissible _ (conjugated w h p.1 m.1 m.2) i.2
  exact ⟨l.mem,h.chart.mono (l.valid.short h.toSystem.toAction) (by decide)⟩

def profile (χ : J → G → ℂˣ) (T : Set G) (x : G) := fun j => column χ j T x

omit h [DecidableEq J] in
theorem profiles (t : Samples V s Y D π χ T b) (a : Action V s Y (axis D) M e π) :
    Record V s Y (axis D) (Row V s Y D π T) (profile χ T) (Fin (depth Y)) := by
  refine ⟨fun x i => ⁅x,b i⁆,fun x p i => ?_,fun x p y q eq => ?_⟩
  · have r := t.admissible x p i
    exact ⟨r.mem,a.toChart.mono (r.valid.short a) (by decide)⟩
  · exact funext fun j => t.determines _ p _ q j (fun i => congrArg (χ j) (congrFun eq i))

end BabaiDiameter.TestingRows
