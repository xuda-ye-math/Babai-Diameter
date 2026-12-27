import BabaiDiameter.Selection.Separate
import BabaiDiameter.Columns.Setting

/-! Recovering a local permutation from a short list of conjugates. -/
set_option autoImplicit false
namespace BabaiDiameter.Selection
open Finset
open Real (log log_pow log_le_log log_nonneg)
variable {α : Type*} [Fintype α] [DecidableEq α] {Y s : ℝ}
open Matrix Diagonal Blocks
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {M : G → Matrix I I ℂ} {d : G → I → ℂ} {L : Subgroup G}
  {e : I → J} {π : G → Equiv.Perm J} {x y z : G} {i j : I} {k n : ℕ}

def Probes (V : BallSystem G) (s Y : ℝ) (L : Subgroup G) (π : G → Equiv.Perm J) : Prop :=
  ∃ t : Fin (depth Y) → G, (∀ a, t a ∈ L ∧ Within V s Y 114 (t a)) ∧
    ∀ y, Within V s Y 90 y → (∀ a, t a*y = y*t a) → π y = 1

theorem probes (h : Spectra V s Y L M d) (r : Labels V s Y L d k e)
    (a : Action V s Y L M e π) (comm : ∀ x ∈ L, ∀ y ∈ L, x*y=y*x) : Probes V s Y L π := by
  obtain ⟨t,p,q⟩ := separate h r comm
  refine ⟨t,p,fun y m c => ?_⟩
  apply (a.pattern y m).unique _ r.onto (h.toChart.unit m (by decide)) (h.toChart.small (by decide))
  intro i j n
  obtain ⟨b,u⟩ := q i j n
  have s := (p b).1
  have l := h.toChart.mono (p b).2 (show 114 ≤ 120 by decide)
  exact le_of_not_gt fun v => u.not_ge (h.match_entry m s l s l (c b) v)

open Columns Phases
universe u

theorem setting {ι : Type u} [Fintype ι] [DecidableEq ι] {N : G → Matrix ι ι ℂ}
    (h : Chart V s Y N) (D : Subgroup G) [D.Normal] (two : Layers.Two D) :
    ∃ U ∈ unitaryGroup ι ℂ, ∃ J : Type u, ∃ _inst : DecidableEq J, ∃ e : ι → J,
      ∃ π : G → Equiv.Perm J, ∃ χ, Setting V s Y D (fun x => coord U (N x)) e π χ ∧
        Probes V s Y (axis D) π := by
  classical
  have comm : ∀ x ∈ axis D, ∀ y ∈ axis D, x*y=y*x := fun _ p _ q => axis_comm p q
  obtain ⟨U,u,d,p⟩ := h.diagonalize (axis D) comm
  obtain ⟨k,r⟩ := h.stabilize (axis D) d
  obtain ⟨π,a⟩ := r.labels.action p
  obtain ⟨χ,g⟩ := system a
  exact ⟨U,u,_,inferInstance,_,π,χ,⟨g,two⟩,probes p r.labels a comm⟩

end BabaiDiameter.Selection
