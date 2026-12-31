import BabaiDiameter.LogLog.ScreenUse

/-! The difference that fails the centralizer test also pays for the
volume ratio in the unconditional probability of its order. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

open BabaiDiameter.Testing (Scale)
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R b α t : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {v y : Matrix I I ℂ} {u : Settings α} {μ ν : Law G}

open Conjugacy
open scoped Classical
variable {w H l : ℝ} {d : Device α}

def orderMass (V : BallSystem G) (k : ℕ) : ℝ :=
  (diffLaw (unifOn (V.sets 1) ⟨1,V.one zero_le_one⟩)).pr (fun z => orderOf z = k)

theorem Radii.failure (T : Radii V s R) (le : 2*T.b ≤ l)
    (bad : ¬ T.Regular) :
    ∃ x ∈ V.sets 2, x ≠ 1 ∧ s.ζ*s.n/100 < center V l x ∧
      exp (-(3*center V l x)) ≤ orderMass V (orderOf x) := by
  unfold Regular at bad
  push Not at bad
  obtain ⟨x,hx,no⟩ := bad
  obtain ⟨mem,ne,many⟩ := T.mem.mp hx
  have h := central V x T.bp le
  have lt : s.ζ*s.n/100 < center V l x := by
    by_contra! hn
    obtain ⟨C,sz,a⟩ := h
    exact no ⟨C,sz.trans (exp_le_exp.mpr hn),a⟩
  refine ⟨x,mem,ne,lt,?_⟩
  have bound := h.mass (Finset.Subset.refl _) (diffLaw T.data.ν)
    (fun z => orderOf z = orderOf x)
    (fun g _ => SemiconjBy.orderOf_eq g (by show g*(g⁻¹*x*g)=x*g; group))
  have size : T.data.M ≤ exp (center V l x) :=
    T.ratio.trans (exp_le_exp.mpr lt.le)
  have p : 1/2 ≤ exp (center V l x)*(exp (center V l x)*orderMass V (orderOf x)) :=
    many.trans (mul_le_mul size bound
      (Finset.sum_nonneg fun _ _ => Law.mass_nonneg _ _) (exp_pos _).le)
  rw [← mul_assoc,← exp_add] at p
  apply le_of_mul_le_mul_left _ (exp_pos (center V l x + center V l x))
  apply le_trans _ p
  rw [← exp_add,show center V l x + center V l x + -(3*center V l x) = -center V l x by ring,
    exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by
    linarith only [lt,s.slack,add_one_le_exp (center V l x)])

variable [Fintype G] [Nonempty I]

theorem Choice.retained (q : Choice d V w H R)
    (m : Model (V.sets R) (exp (-(50*w))) ((Fintype.card I:ℝ)⁻¹*d.factorBound) M)
    (gap : Gap (V.sets 2) α M) (dim : (Fintype.card I:ℝ) ≤ exp w)
    (le : 2*w^3 ≤ l) :
    ∃ x ∈ V.sets 2, x ≠ 1 ∧ H/(d.K*w) < center V l x ∧
      exp (-(3*center V l x)) ≤ orderMass V (orderOf x) := by
  have bad : ¬q.T.Regular := by
    intro ok
    obtain ⟨ρ,st,op,bd⟩ := uniform gap d.asmall
    rw [← q.err] at m
    obtain ⟨v,e,_⟩ := q.setup.complete ok m st op ((maxCoeff_mono q.T.subset).trans bd)
    rw [← q.height] at dim
    exact e.dimension.not_ge dim
  obtain ⟨x,hx,nx,lt,p⟩ := q.T.failure
    ((mul_le_mul_of_nonneg_left q.bl (by norm_num : (0:ℝ) ≤ 2)).trans le) bad
  exact ⟨x,hx,nx,q.lo.trans_lt lt,p⟩

end BabaiDiameter.LogLog.Screen
