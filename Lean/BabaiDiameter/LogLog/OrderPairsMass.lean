import BabaiDiameter.LogLog.OrderPairsList
import BabaiDiameter.LogLog.PowerRescale

/-! Count ordered differences directly. A conjugate of a short element
can be paired with any starting point in the short ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Screen Real
open scoped Classical

variable {G : Type} [Group G]

open Finset Conjugacy

def table (A : Finset G) (t : ℕ) : Finset (G × G) :=
  (A ×ˢ A).filter fun u => orderOf (u.1⁻¹*u.2) = t

theorem mem_table {A : Finset G} {t : ℕ} {u : G × G} :
    u ∈ table A t ↔ (u.1 ∈ A ∧ u.2 ∈ A) ∧ orderOf (u.1⁻¹*u.2) = t := by
  simp only [table,mem_filter,mem_product]

theorem mass (V : BallSystem G) (t : ℕ) :
    orderMass V t = ((table (V.sets 1) t).card:ℝ) /
      (((V.sets 1).card:ℝ)*(V.sets 1).card) := by
  let A := V.sets 1
  have ne : A.Nonempty := ⟨1,V.one zero_le_one⟩
  let μ := unifOn A ne
  have supp : (μ.prod μ).support = A ×ˢ A := by
    ext u
    rw [Law.mem_support_prod,mem_product]
    simp only [μ,support_unifOn]
  change (diffLaw μ).pr (fun z => orderOf z = t) = _
  rw [diffLaw,Law.pr_map,Law.pr_eq_sum_support,supp]
  change ∑ u ∈ table A t, (μ.prod μ).mass u = _
  have f (u : G × G) (h : u ∈ table A t) :
      (μ.prod μ).mass u = 1/((A.card:ℝ)*A.card) := by
    obtain ⟨⟨a,b⟩,_⟩ := mem_table.mp h
    unfold μ
    rw [Law.mass_prod,mass_unifOn,mass_unifOn,ite_eq_left a,ite_eq_left b,div_mul_div_comm,one_mul]
  rw [sum_congr rfl f,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem orbit_count (V : BallSystem G) {s : ℝ} (p : 0 < s) (z : G) (mem : z ∈ V.sets s) :
    (V.sets s).card*(V.sets s).card ≤ (table (V.sets (4*s)) (orderOf z)).card*
      ((V.sets (2*s)).filter fun g => Commute g z).card := by
  let A := V.sets s
  let f (h : G) := h*z*h⁻¹
  let C := (V.sets (2*s)).filter fun g => Commute g z
  let D := A.image f
  have many : A.card ≤ D.card*C.card := by
    have maps : Set.MapsTo f (A:Set G) (D:Set G) := fun _ h => mem_image_of_mem f h
    have cost (y : G) (hy : y ∈ D) : (A.filter fun g => f g = y).card ≤ C.card := by
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      apply card_le_card_of_injOn (fun h => g⁻¹*h) _ (fun _ _ _ _ e => mul_left_cancel e)
      intro h hh
      obtain ⟨ha,eq⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨V.mono (by linarith only : s+s ≤ 2*s)
        (V.diff p.le p.le hg ha),OneNear.difference eq.symm⟩
    rw [card_eq_sum_card_fiberwise maps]
    apply le_trans (sum_le_sum cost)
    rw [sum_const,smul_eq_mul]
  have fit : A.card*D.card ≤ (table (V.sets (4*s)) (orderOf z)).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun u => (u.1,u.1*u.2))
    · intro u hu
      obtain ⟨a,y⟩ := u
      obtain ⟨ha,hy⟩ := mem_product.mp hu
      obtain ⟨g,hg,eq⟩ := mem_image.mp hy
      change f g = y at eq
      subst y
      have len := V.conjugate p.le p.le hg mem
      refine mem_table.mpr ⟨⟨V.mono (by linarith only [p] : s ≤ 4*s) ha,
        V.mono (by linarith only : s+(2*s+s) ≤ 4*s)
          (V.mul p.le (by positivity) ha len)⟩,?_⟩
      change orderOf (a⁻¹*(a*f g)) = _
      rw [inv_mul_cancel_left]
      exact SemiconjBy.orderOf_eq g⁻¹ (by show g⁻¹*(g*z*g⁻¹) = z*g⁻¹; group)
    · rintro ⟨a,y⟩ _ ⟨b,w⟩ _ h
      obtain ⟨rfl,e⟩ := Prod.mk.inj h
      exact Prod.ext rfl (mul_left_cancel e)
  exact (Nat.mul_le_mul_left A.card many).trans
    ((Nat.mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ fit))

theorem lower (V : BallSystem G) {s : ℝ} (p : 0 < s) (z : G) (mem : z ∈ V.sets s) :
    exp (-(center V (2*s) z + 2*(log ((V.sets (4*s)).card:ℝ)-log ((V.sets s).card:ℝ)))) ≤
      orderMass (V.dilate (by positivity : 0 ≤ 4*s)) (orderOf z) := by
  have ap : 0 < ((V.sets s).card:ℝ) := Nat.cast_pos.mpr (V.positive p.le)
  have bp : 0 < ((V.sets (4*s)).card:ℝ) := Nat.cast_pos.mpr (V.positive (by positivity))
  have cp := center_pos V (by positivity : 0 ≤ 2*s) z
  have scale : (V.dilate (by positivity : 0 ≤ 4*s)).sets 1 = V.sets (4*s) := by
    change V.sets (1*(4*s)) = _
    rw [one_mul]
  rw [mass,scale,show ∀ a b c : ℝ, -(c+2*(b-a)) = (a+a-c)-(b+b) by
    intro a b c; ring,exp_sub,exp_sub,exp_add,exp_add,exp_log ap,exp_log bp,
    center,exp_log cp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (div_le_iff₀ cp).mpr (by exact_mod_cast orbit_count V p z mem)

end BabaiDiameter.LogLog.Orders
