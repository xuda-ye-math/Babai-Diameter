import BabaiDiameter.Blocks.Labels
import BabaiDiameter.Blocks.ActionBounds

/-! The finite block data obtained from a normal abelian subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement
variable {L : Subgroup G} {d : G → I → ℂ} {i j : I} {k : ℕ}
variable {π : G → Equiv.Perm J}

structure Action (V : BallSystem G) (s Y : ℝ) (L : Subgroup G)
    (M : G → Matrix I I ℂ) (e : I → J) (π : G → Equiv.Perm J) : Prop extends Chart V s Y M where
  onto : Function.Surjective e
  pattern : ∀ y, Within V s Y 90 y → Follows e (π y) (M y) (tiny Y 90)
  scalar : ∀ x ∈ L, Within V s Y 110 x → Cellwise e (M x) (tiny Y 180)
  fixed : ∀ y, Within V s Y 90 y → (∀ x ∈ L, Within V s Y 112 x →
    Cellwise e (M x) (tiny Y 180) → x*y=y*x) → π y = 1

theorem Labels.action [L.Normal] (r : Labels V s Y L d k e) (h : Spectra V s Y L M d) :
    ∃ π : G → Equiv.Perm J, Action V s Y L M e π := by
  have f := h.toChart
  have : Finite J := Finite.of_surjective e r.onto
  have small := f.small (by decide : 2 ≤ 90)
  have pick (y : G) : ∃ σ : Equiv.Perm J, Within V s Y 90 y →
      Follows e σ (M y) (tiny Y 90) := by
    by_cases hy : Within V s Y 90 y
    · obtain ⟨σ,p⟩ := pattern r.onto r.eq (h.reflexive r.toStableAt)
        (f.unit hy (by decide)) small (fun _ _ _ _ => h.transport r.toStableAt hy)
      exact ⟨σ,fun _ => p⟩
    · exact ⟨1,fun a => (hy a).elim⟩
  choose π q using pick
  refine ⟨π,f,r.onto,q,fun x a b => r.scalar h ⟨a,V.mono (f.base k) b⟩,?_⟩
  intro y hy c
  apply (q _ hy).unique _ r.onto (f.unit hy (by decide)) small
  intro i j ne
  apply le_of_not_gt
  intro t
  have co (x : G) (hx : x ∈ tests V s Y L k) : x*y=y*x :=
    c x hx.1 (V.mono (f.fit (Nat.le_succ_of_le r.bound)) hx.2) (r.scalar h hx)
  exact ne ((r.eq _ _).mpr (.rel _ _ (h.fixed r.toStableAt hy co t)))

universe u
theorem Chart.partition {ι : Type u} [Fintype ι] [DecidableEq ι] {N : G → Matrix ι ι ℂ}
    (h : Chart V s Y N) (L : Subgroup G) [L.Normal]
    (comm : ∀ x ∈ L, ∀ y ∈ L, x*y=y*x) :
    ∃ U ∈ unitaryGroup ι ℂ, ∃ J : Type u, ∃ e : ι → J, ∃ π : G → Equiv.Perm J,
      Action V s Y L (fun x => coord U (N x)) e π := by
  obtain ⟨U,u,d,p⟩ := h.diagonalize L comm
  obtain ⟨k,r⟩ := h.stabilize L d
  obtain ⟨π,q⟩ := r.labels.action p
  exact ⟨U,u,_,_,π,q⟩

end BabaiDiameter.Blocks
