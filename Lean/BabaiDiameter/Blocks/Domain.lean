import BabaiDiameter.Blocks.Chart

/-! Restriction, change of basis and correction on a whole subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement

attribute [local irreducible] Length.stretch

theorem ofModelAt [Fintype G] {k X R : ℝ} {v : G → ℝ} {d : ℕ}
    {N : G → Matrix (Fin d) (Fin d) ℂ} (reg : Regime k X)
    (p : ModelAt v k X R N) (sn : 0 ≤ s) (fit : s*Length.stretch X^300 ≤ R) :
    Chart (displacementBalls v) s (Length.stretch X) N := by
  have h : 10^10 ≤ Length.stretch X := by linarith only [reg.large,Length.scale_le reg]
  have size : (d:ℝ) ≤ Length.stretch X := by
    rw [Length.stretch]
    exact p.small.trans (pow_le_pow_right₀ reg.xpos (show 2 ≤ 10^7 by decide))
  have pos : 0 < Length.stretch X := lt_of_lt_of_le (by norm_num) h
  let V := displacementBalls v
  refine ⟨h,sn,by simpa only [Fintype.card_fin] using size,
    p.model.restrict (V.mono fit) (V.one (by positivity)) (fun _ => V.inv) ?_,?_⟩
  · rw [tiny]
    exact Length.precision reg (by decide)
  · intro x hx
    exact p.separated x (V.mono fit hx)

theorem frob_coord {U : Matrix I I ℂ} (u : U ∈ unitaryGroup I ℂ) (A : Matrix I I ℂ) :
    (coord U A - 1).frobeniusNorm = (A-1).frobeniusNorm := by
  have b : Uᴴ * U = 1 := u.1
  have a : U * Uᴴ = 1 := u.2
  have c : (Uᴴ)ᴴ*Uᴴ = 1 := by rwa [conjTranspose_conjTranspose]
  have e : coord U A - 1 = Uᴴ*(A-1)*U := by
    rw [coord,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,b]
  rw [e,frobeniusNorm_mul_coisometry _ a,frobeniusNorm_isometry_mul c]

namespace Chart
variable (h : Chart V s Y M)
include h

theorem basis {U : Matrix I I ℂ} (u : U ∈ unitaryGroup I ℂ) :
    Chart V s Y (fun x => coord U (M x)) := by
  have p := h.model
  refine ⟨h.large,h.start,h.size,⟨p.dimension,p.nonneg,p.one,p.inv,
    fun x hx => coord_unit u (p.unitary _ hx),?_,?_,?_⟩,?_⟩
  · have t : Uᴴ*U = 1 := u.1
    rw [p.identity,coord,Matrix.mul_one,t]
  · intro x hx
    rw [p.adjoint _ hx,coord,coord,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  · intro x hx y hy hxy
    rw [← coord_mul u,coord_dist u]
    exact p.approx _ hx _ hy hxy
  · intro x hx ne z hz
    dsimp only
    rw [← coord_scalar u z,coord_dist u]
    exact h.sep _ hx ne z hz

theorem restrict (H : Subgroup G) [Fintype H] :
    Chart (V.restrict H) s Y (fun x => M x) := by
  have p := h.model
  refine ⟨h.large,h.start,h.size,⟨p.dimension,p.nonneg,(V.restrict H).one (h.nn _),
    fun _ => (V.restrict H).inv,fun _ a => p.unitary _ (V.mem_restrict.mp a),p.identity,
    fun _ a => p.adjoint _ (V.mem_restrict.mp a),fun _ a _ b c =>
    p.approx _ (V.mem_restrict.mp a) _ (V.mem_restrict.mp b) (V.mem_restrict.mp c)⟩,?_⟩
  intro x hx ne
  exact h.sep _ (V.mem_restrict.mp hx) (fun u => ne (Subtype.ext u))

theorem faithful [Finite G] (H : Subgroup G) (inside : ∀ x ∈ H, Within V s Y 300 x) :
    ∃ ρ : UnitaryRep H I, Function.Injective ρ ∧ ∀ x : H, (ρ x - M x).opNorm ≤ 4*tiny Y 1000 := by
  have t : tiny Y 1000 ≤ 1/10^10 :=
    (tiny_one h.one (by decide)).trans (one_div_le_one_div_of_le (by norm_num) h.large)
  exact Correction.faithful h.model h.sep (by linarith) (by linarith) H inside

end Chart

end BabaiDiameter.Blocks
