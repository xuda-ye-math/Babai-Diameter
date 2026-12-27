import BabaiDiameter.Blocks.Transport
import BabaiDiameter.Blocks.Dimension

/-! Components of the stable graph and the scalar approximants on each component. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement
variable {L : Subgroup G} {d : G → I → ℂ} {i j : I} {k : ℕ}

open Relation

def Cellwise (e : I → J) (A : Matrix I I ℂ) (δ : ℝ) : Prop :=
  ∃ w : J → ℂ, (∀ b, ‖w b‖ = 1) ∧ (A - diagonal (w ∘ e)).opNorm ≤ δ

structure Labels (V : BallSystem G) (s Y : ℝ) (L : Subgroup G)
    (d : G → I → ℂ) (k : ℕ) (e : I → J) : Prop extends StableAt V s Y L d k where
  onto : Function.Surjective e
  eq : ∀ i j, e i = e j ↔ EqvGen (edge V s Y L d k) i j

omit [DecidableEq I] in
theorem StableAt.labels (r : StableAt V s Y L d k) :
    Labels V s Y L d k (Quotient.mk (EqvGen.setoid (edge V s Y L d k))) :=
  ⟨r,Quotient.mk_surjective,fun _ _ => ⟨Quotient.exact,fun h => Quotient.sound (s:=EqvGen.setoid (edge V s Y L d k)) h⟩⟩

namespace Labels
variable (r : Labels V s Y L d k e) (h : Spectra V s Y L M d)
include r h

theorem scalar (hx : x ∈ tests V s Y L k) :
    Cellwise e (M x) (tiny Y 180) := by
  choose j hj using r.onto
  have f := h.toChart
  have p := f.one
  have m : Within V s Y 120 x :=
    f.mono (V.mono (f.fit (Nat.le_succ_of_le r.bound)) hx.2) (by decide)
  have t : 0 ≤ threshold Y k :=
    (positive p 210).le.trans (f.low (Nat.le_succ_of_le r.bound))
  have z (i : I) : ‖d x i - d x (j (e i))‖ ≤ tiny Y 190 := by
    have reach := (r.eq i (j (e i))).mp (hj _).symm
    have b := diameter (d:=d x) t (fun _ _ a => a x hx) reach
    exact b.trans ((mul_le_mul_of_nonneg_left (f.high k) (Nat.cast_nonneg _)).trans
      (absorb p f.size (by decide)))
  refine ⟨fun b => d x (j b),fun _ => h.phase _ _,?_⟩
  apply (opNorm_sub_le_add_sub _ (diagonal (d x)) _).trans
  rw [diagonal_sub]
  exact Diagonal.budget p f.two ((h.close _ hx.1 m).trans (tiny_le p (by decide)))
    ((opNorm_diagonal_le (positive p 190).le z).trans (tiny_le p (by decide)))

end Labels

end BabaiDiameter.Blocks
