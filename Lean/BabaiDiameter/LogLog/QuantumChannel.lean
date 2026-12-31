import Shared.LinearAlgebra.MatrixFunctions

/-! Finite Kraus maps, their adjoints and a comparison of quadratic tests.
No invertibility is required, including for the image of a supported pair. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Quantum
open Matrix
open scoped ComplexOrder

variable {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]

/-- The kernel of the reference state is contained in the kernel of the first. -/
def supported (A B : Matrix ι ι ℂ) : Prop :=
  ∀ v : ι → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0

/-- Finite relative entropy, used only on supported positive pairs. -/
def rel [DecidableEq ι] (A B : Matrix ι ι ℂ) : ℝ :=
  (trace (A * (cfc Real.log A - cfc Real.log B))).re

def channel (K : J → Matrix κ ι ℂ) (A : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ j, K j * A * (K j)ᴴ

def pull (K : J → Matrix κ ι ℂ) (Y : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  ∑ j, (K j)ᴴ * Y * K j

variable {A B : Matrix ι ι ℂ} (K : J → Matrix κ ι ℂ)

omit [Fintype κ] in
theorem channel_pos (ha : A.PosSemidef) : (channel K A).PosSemidef :=
  posSemidef_sum _ fun j _ => ha.mul_mul_conjTranspose_same (K j)

theorem supported.channel (hb : B.PosSemidef) (hs : supported A B) :
    supported (channel K A) (channel K B) := by
  intro v hv
  unfold Quantum.channel at hv
  have zero : ∑ j, star v ⬝ᵥ (K j * B * (K j)ᴴ) *ᵥ v = 0 := by
    rw [← dotProduct_sum, ← sum_mulVec, hv, dotProduct_zero]
  have single := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => (hb.mul_mul_conjTranspose_same (K j)).dotProduct_mulVec_nonneg v)).mp zero
  unfold Quantum.channel
  rw [sum_mulVec]
  refine Finset.sum_eq_zero fun j hj => ?_
  have z := single j hj
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← conjTranspose_conjTranspose (K j),
    ← star_mulVec, conjTranspose_conjTranspose] at z
  rw [← mulVec_mulVec, ← mulVec_mulVec, hs _ (hb.dotProduct_mulVec_zero_iff.mp z), mulVec_zero]

theorem trace_pull (A : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    trace (A * pull K Y) = trace (channel K A * Y) := by
  unfold pull channel
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc, trace_mul_comm _ (K j)]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] in
theorem pull_star (Y : Matrix κ κ ℂ) : pull K Yᴴ = (pull K Y)ᴴ := by
  simp only [pull,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

variable [DecidableEq ι] (hk : ∑ j, (K j)ᴴ * K j = 1)
include hk

theorem trace_channel (A : Matrix ι ι ℂ) : trace (channel K A) = trace A := by
  unfold channel
  rw [trace_sum]
  trans ∑ j, trace ((K j)ᴴ * K j * A)
  · exact Finset.sum_congr rfl fun j _ => trace_mul_cycle _ _ _
  rw [← trace_sum, ← Matrix.sum_mul, hk, Matrix.one_mul]

theorem schwarz (Y : Matrix κ κ ℂ) :
    pull K (Yᴴ * Y) - (pull K Y)ᴴ * pull K Y =
      ∑ j, (Y * K j - K j * pull K Y)ᴴ * (Y * K j - K j * pull K Y) := by
  let W := pull K Y
  have term (j : J) :
      (Y * K j - K j * W)ᴴ * (Y * K j - K j * W) =
        ((K j)ᴴ * (Yᴴ * Y) * K j - (K j)ᴴ * Yᴴ * K j * W) -
        (Wᴴ * ((K j)ᴴ * Y * K j) - Wᴴ * ((K j)ᴴ * K j) * W) := by
    simp only [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  change _ = ∑ j, (Y * K j - K j * W)ᴴ * (Y * K j - K j * W)
  simp_rw [term, Finset.sum_sub_distrib]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hk, Matrix.mul_one]
  change _ = pull K (Yᴴ * Y) - pull K Yᴴ * W - (Wᴴ * W - Wᴴ * W)
  rw [sub_self, sub_zero, pull_star]

theorem pull_test_le (ha : A.PosSemidef) (Y : Matrix κ κ ℂ) :
    (trace (A * ((pull K Y)ᴴ * pull K Y))).re ≤ (trace (channel K A * (Yᴴ * Y))).re := by
  rw [← trace_pull, ← sub_nonneg, ← Complex.sub_re, ← trace_sub,
    ← Matrix.mul_sub, schwarz K hk, Matrix.mul_sum, trace_sum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  let X := Y * K j - K j * pull K Y
  change 0 ≤ (trace (A * (Xᴴ * X))).re
  rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same X).trace_nonneg).1

omit hk [DecidableEq ι] in
/-- The quadratic test after changing the resolvent variable to the unit interval. -/
def test (u : ℝ) (A B Y : Matrix ι ι ℂ) : ℝ :=
  2 * (trace (A * Y)).re - (1-u) * (trace (B * (Y * Yᴴ))).re - u * (trace (A * (Yᴴ * Y))).re

theorem test_le (ha : A.PosSemidef) (hb : B.PosSemidef)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (Y : Matrix κ κ ℂ) :
    test u (channel K A) (channel K B) Y ≤ test u A B (pull K Y) := by
  have b := pull_test_le K hk hb Yᴴ
  rw [pull_star,conjTranspose_conjTranspose,conjTranspose_conjTranspose] at b
  unfold test
  rw [trace_pull]
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hu.2)))
    (mul_le_mul_of_nonneg_left (pull_test_le K hk ha Y) hu.1)

end BabaiDiameter.LogLog.Quantum
