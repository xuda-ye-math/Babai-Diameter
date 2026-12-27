import BabaiDiameter.Models.Compression

/-! Polar correction gives exact inversion and a local model. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix
open scoped Matrix.Norms.L2Operator
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  {Ω : Finset G} {δ σ : ℝ}

def Separated (Ω : Finset G) (σ : ℝ) (M : G → Matrix I I ℂ) : Prop :=
  ∀ x ∈ Ω, x ≠ 1 → ∀ z : ℂ, ‖z‖ = 1 → σ ≤ (M x - z • (1 : Matrix I I ℂ)).opNorm

theorem polar_model [Nonempty I] (T : G → Matrix I I ℂ) (small : δ < 1) (nn : 0 ≤ δ)
    (one : 1 ∈ Ω) (inv : ∀ x ∈ Ω, x⁻¹ ∈ Ω)
    (identity : T 1 = 1) (adj : ∀ x : G, T x⁻¹ = (T x)ᴴ)
    (contraction : ∀ x, (T x).opNorm ≤ 1)
    (approx : ∀ x ∈ Ω, ∀ y ∈ Ω, (T (x*y) - T x * T y).opNorm ≤ δ)
    (sep : Separated Ω σ T) :
    ∃ M : G → Matrix I I ℂ, LocalModel Ω (4*δ) M ∧ Separated Ω (σ-δ) M ∧
      ∀ x ∈ Ω, (M x - T x).opNorm ≤ δ := by
  let M := fun g => polarUnitary (T g)
  have close (x : G) (hx : x ∈ Ω) : (1 - (T x)ᴴ * T x).opNorm ≤ δ := by
    have b := approx _ (inv _ hx) _ hx
    rwa [inv_mul_cancel, identity, adj] at b
  have point (x : G) (hx : x ∈ Ω) : (M x - T x).opNorm ≤ δ :=
    (polar_error _).trans (close x hx)
  refine ⟨M, ⟨inferInstance, by positivity, one, inv, fun _ _ => polar_unitary _,
    ?_, ?_, ?_⟩, ?_, point⟩
  · unfold M
    rw [identity, polar_one]
  · intro x hx
    unfold M
    rw [adj]
    apply polar_adjoint
    rw [← adj]
    exact (close _ (inv _ hx)).trans_lt small
  · intro x hx y hy hxy
    have u : (M y).opNorm ≤ 1 := opNorm_le_one_of_unitary (polar_unitary _)
    have product : (M x * M y - T x * T y).opNorm ≤ δ + δ :=
      (opNorm_mul_sub_mul_le (contraction x) u).trans (add_le_add (point x hx) (point y hy))
    apply (opNorm_sub_le_add_sub _ (T (x*y)) _).trans
    have middle := opNorm_sub_le_add_sub (T (x*y)) (T x * T y) (M x * M y)
    rw [opNorm_sub_comm (T x * T y)] at middle
    linarith only [point _ hxy, approx _ hx _ hy, product, middle]
  · intro x hx ne z hz
    have le := opNorm_sub_opNorm_le (T x - z • (1 : Matrix I I ℂ)) (M x - z • 1)
    rw [sub_sub_sub_cancel_right, opNorm_sub_comm (T x) (M x)] at le
    linarith only [le,point x hx,sep x hx ne z hz]

namespace UnitaryAction
variable (U : UnitaryAction G I) {E : Matrix I I ℂ}

def Separates (Ω : Finset G) (σ : ℝ) (E : Matrix I I ℂ) : Prop :=
  ∀ x ∈ Ω, x ≠ 1 → ∀ z : ℂ, ‖z‖ = 1 → σ < ‖E * U.shift x z * E‖

theorem from_projection (one : 1 ∈ Ω) (inv : ∀ x ∈ Ω, x⁻¹ ∈ Ω)
    (proj : IsStarProjection E) (ne : E ≠ 0)
    (small : δ^2 < 1) (almost : ∀ x ∈ Ω, U.leak E x ≤ δ) (sep : U.Separates Ω σ E) :
    ∃ M : G → Matrix (Fin E.rank) (Fin E.rank) ℂ,
      LocalModel Ω (4*δ^2) M ∧ Separated Ω (σ-δ^2) M := by
  have pos : 0 < E.rank := Nat.pos_of_ne_zero (mt rank_eq_zero_iff.mp ne)
  let : Nonempty (Fin E.rank) := Fin.pos_iff_nonempty.mp pos
  obtain ⟨W,iso,range⟩ := proj.exists_isometry
  have scalar : Separated Ω σ (U.compress W) := by
    intro x hx nx z hz
    rw [U.compress_scalar iso range]
    exact (sep x hx nx z hz).le
  obtain ⟨M,localModel,separate,_⟩ := polar_model (U.compress W) small (sq_nonneg _) one inv
    (U.compress_one iso) (U.compress_inv W) (U.compress_norm iso)
    (fun x hx y hy => U.compress_error iso range (almost x hx) (almost y hy)) scalar
  exact ⟨M,localModel,separate⟩

end UnitaryAction
end BabaiDiameter
