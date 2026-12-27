import BabaiDiameter.Conjugacy.Projection

/-! Positivity after subtracting the constant kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.Conjugacy.Data
open Finset Moments
open scoped ComplexConjugate
variable {G : Type*} [Group G] (d : Data G) {q : Law G} (hq : q.support ⊆ d.A)
  (f : G → ℂ)
include hq

theorem single (g : G) (hg : g ∈ d.B) :
    ‖cx q f‖^2 ≤ d.F.card *
      (q.prod q).ex (fun p => (diffLaw d.ν).mass (g⁻¹*(p.1⁻¹*p.2)*g) *
        (conj (f p.1) * f p.2).re) := by
  apply le_trans (partition_sq q f d.F (fun u => (shifted d.ν (u*g)).mass)
    (fun u hu => Law.sum_mass_of_subset _ (d.shift_in _ _ (hq hu) hg)))
  apply le_of_eq
  congr 1
  refine Law.ex_congr_support _ fun p hp => ?_
  have h := hq (Law.mem_support_prod.mp hp).1
  rw [diff_gram _ _ _ (d.shift_in _ _ h hg),
    show (p.1*g)⁻¹*(p.2*g) = g⁻¹*(p.1⁻¹*p.2)*g by group]

theorem positive :
    ‖cx q f‖^2 ≤ (q.prod q).ex (fun p =>
      d.N (p.1⁻¹*p.2) * (conj (f p.1) * f p.2).re) := by
  let R := fun g (p : G × G) => (diffLaw d.ν).mass (g⁻¹*(p.1⁻¹*p.2)*g) *
    (conj (f p.1) * f p.2).re
  have av : ‖cx q f‖^2 ≤ (unifOn d.B d.b).ex fun g => d.F.card * (q.prod q).ex (R g) :=
    Law.const_le_ex_support _ (by rw [support_unifOn]; exact d.single hq f)
  apply av.trans_eq
  rw [ex_unifOn,← mul_sum,← Law.ex_sum]
  simp only [N,M,mul_assoc (_ : ℝ),sum_mul,Law.ex_const_mul]
  unfold R
  ring

end BabaiDiameter.Conjugacy.Data
