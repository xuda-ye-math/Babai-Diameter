import BabaiDiameter.Blocks.Grid

/-! Simultaneous diagonalizers and a stable relation on the coordinates. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement
variable {L : Subgroup G} {d : G → I → ℂ} {i j : I} {k : ℕ}

structure Spectra (V : BallSystem G) (s Y : ℝ) (L : Subgroup G)
    (M : G → Matrix I I ℂ) (d : G → I → ℂ) : Prop extends Chart V s Y M where
  phase : ∀ x i, ‖d x i‖ = 1
  close : ∀ x ∈ L, Within V s Y 120 x → (M x - diagonal (d x)).opNorm ≤ tiny Y 340

theorem Chart.diagonalize (h : Chart V s Y M) (L : Subgroup G)
    (comm : ∀ x ∈ L, ∀ y ∈ L, x*y=y*x) :
    ∃ U ∈ unitaryGroup I ℂ, ∃ d, Spectra V s Y L (fun x => coord U (M x)) d := by
  let T := {x : G | x ∈ L ∧ Within V s Y 120 x}
  obtain ⟨U,u,d,p,t⟩ := Diagonal.commuting (by linarith only [h.large]) h.size h.model T
    (fun _ a => h.mono a.2 (by decide))
    (fun _ a _ b => h.mul a.2 b.2 (by decide) (by decide))
    (fun _ a _ b => comm _ a.1 _ b.1)
  exact ⟨U,u,d,h.basis u,p,fun x a b => t x ⟨a,b⟩⟩

structure StableAt (V : BallSystem G) (s Y : ℝ) (L : Subgroup G)
    (d : G → I → ℂ) (k : ℕ) : Prop where
  bound : k ≤ Fintype.card I ^ 2
  step : ∀ i j, edge V s Y L d k i j → edge V s Y L d (k+1) i j

theorem Chart.stabilize (h : Chart V s Y M) (L : Subgroup G) (d : G → I → ℂ) :
    ∃ k, StableAt V s Y L d k := by
  obtain ⟨k,b,t⟩ := stable (fun n (ij : I × I) => edge V s Y L d n ij.1 ij.2)
    (fun _ _ => h.refine_edge)
  rw [Fintype.card_prod,← sq] at b
  exact ⟨k,b,fun i j => t (i,j)⟩

end BabaiDiameter.Blocks
