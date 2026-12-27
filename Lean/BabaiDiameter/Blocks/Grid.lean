import BabaiDiameter.Blocks.Domain
import BabaiDiameter.Blocks.Stable

/-! Nested test domains and shrinking comparison thresholds. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement
variable {L : Subgroup G} {d : G → I → ℂ} {i j : I} {k : ℕ}

noncomputable def radius (s Y : ℝ) (k : ℕ) := s*Y^110+k*(s*Y^100)
noncomputable def threshold (Y : ℝ) (k : ℕ) := tiny Y 200-k*tiny Y 230

def tests (V : BallSystem G) (s Y : ℝ) (L : Subgroup G) (k : ℕ) :=
  {x : G | x ∈ L ∧ x ∈ V.sets (radius s Y k)}

def edge (V : BallSystem G) (s Y : ℝ) (L : Subgroup G) (d : G → I → ℂ) (k : ℕ) (i j : I) :=
  ∀ x ∈ tests V s Y L k, ‖d x i - d x j‖ ≤ threshold Y k

namespace Chart
variable (h : Chart V s Y M)
include h

theorem grid_size (le : k ≤ Fintype.card I ^ 2 + 1) : (k:ℝ) ≤ Y^3 := by
  have t : (k:ℝ) ≤ ((Fintype.card I ^ 2 + 1:ℕ):ℝ) := Nat.cast_le.mpr le
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at t
  have r : 1 ≤ Y^2 := one_le_pow₀ h.one
  linarith only [t,pow_le_pow_left₀ (Nat.cast_nonneg _) h.size 2,r,
    mul_le_mul_of_nonneg_left h.two (zero_le_one.trans r)]

theorem low (le : k ≤ Fintype.card I ^ 2 + 1) : tiny Y 210 ≤ threshold Y k := by
  have t := absorb_pow h.one (m:=210) (n:=230) (h.grid_size le) (by decide)
  unfold threshold
  linarith only [t,absorb h.one h.two (m:=200) (n:=210) (by decide)]

theorem high (k : ℕ) : threshold Y k ≤ tiny Y 200 :=
  sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (positive h.one _).le)

theorem base (k : ℕ) : s*Y^110 ≤ radius s Y k :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (h.nn _))

theorem fit (le : k ≤ Fintype.card I ^ 2 + 1) : radius s Y k ≤ s*Y^112 := by
  have a := mul_le_mul_of_nonneg_right (h.grid_size le) (h.nn 100)
  unfold radius
  linarith only [a,h.cost (by decide : 110 < 112),h.cost (by decide : 103 < 112),h.nn 112]

theorem conjugate [L.Normal] (y' : Within V s Y 90 y) (hx : x ∈ tests V s Y L k) :
    y⁻¹*x*y ∈ tests V s Y L (k+1) := by
  have b := V.conjugate (h.nn 90) ((h.nn _).trans (h.base k)) (V.inv y') hx.2
  rw [inv_inv] at b
  refine ⟨Subgroup.Normal.conj_mem' (inferInstance : L.Normal) _ hx.1 _,V.mono ?_ b⟩
  unfold radius
  rw [Nat.cast_succ]
  linarith only [h.cost (by decide : 90 < 100),h.nn 90]

theorem refine_edge (p : edge V s Y L d (k+1) i j) : edge V s Y L d k i j := by
  intro x hx
  have a : radius s Y k ≤ radius s Y (k+1) := by
    unfold radius
    rw [Nat.cast_succ]
    linarith only [h.nn 100]
  apply (p x ⟨hx.1,V.mono a hx.2⟩).trans
  unfold threshold
  rw [Nat.cast_succ]
  linarith only [positive h.one 230]

end Chart

end BabaiDiameter.Blocks
