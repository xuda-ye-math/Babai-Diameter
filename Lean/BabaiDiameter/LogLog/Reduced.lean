import BabaiDiameter.LogLog.Centralizer

/-! Quotients by the centralizer of the residual. A reduced view also
detects commutation with every perfect subgroup of the residual. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Subgroup
open scoped commutatorElement
variable {G Q Q' : Type*} [Group G] [Group Q] [Group Q'] {B : ℝ}

theorem perfect_of_image {E D : Subgroup G} (f : G →* Q)
    (perf : ⁅D,D⁆ = D) (le : E ≤ D) (full : D.map f ≤ E.map f)
    (central : f.ker ≤ Subgroup.centralizer (D : Set G)) :
    D ≤ E := by
  have part (a : G) (ha : a ∈ D) : ∃ u ∈ E, ∃ z ∈ D, z ∈ f.ker ∧ u*z = a := by
    obtain ⟨u,hu,e⟩ := full (show f a ∈ D.map f from ⟨a,ha,rfl⟩)
    refine ⟨u,hu,u⁻¹*a,D.mul_mem (D.inv_mem (le hu)) ha,?_,mul_inv_cancel_left ..⟩
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  refine perf.ge.trans (Subgroup.commutator_le.mpr ?_)
  intro a ha b hb
  obtain ⟨u,hu,z,hz,kz,rfl⟩ := part a ha
  obtain ⟨v,hv,w,_,kw,rfl⟩ := part b hb
  have zz : Commute z (v*w) := (mem_centralizer_iff.mp (central kz) _ hb).symm
  have ww : Commute u w := mem_centralizer_iff.mp (central kw) _ (le hu)
  rw [commutatorElement_mul_left_eq_conj_mul,commutatorElement_eq_one_iff_mul_comm.mpr zz.eq,
    mul_one,mul_inv_cancel,one_mul,commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_eq_one_iff_mul_comm.mpr ww.eq,mul_one,mul_inv_cancel_right]
  exact commutator_le_self E (commutator_mem_commutator hu hv)

namespace View

variable (a : View G Q)

def Reduced (B : ℝ) : Prop :=
  a.q.ker = Subgroup.centralizer (residual B (⊤ : Subgroup a.H) : Set a.H)

def canonical [Finite G] (H : Subgroup G) (B : ℝ) :
    View G (H ⧸ Subgroup.centralizer (residual B (⊤ : Subgroup H) : Set H)) :=
  ⟨H,QuotientGroup.mk' _,QuotientGroup.mk'_surjective _⟩

theorem reduced_canonical [Finite G] (H : Subgroup G) (B : ℝ) : (canonical H B).Reduced B :=
  QuotientGroup.ker_mk' (Subgroup.centralizer (residual B (⊤ : Subgroup H) : Set H))

variable {a} [Finite G]

theorem Reduced.kernel (h : a.Reduced B) :
    a.N = a.H ⊓ Subgroup.centralizer (residual B a.H : Set G) := by
  ext x
  unfold N
  rw [h,mem_inf,← residual_subtype B a.H]
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨g.property,mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact congrArg (fun z : a.H => z.val) (mem_centralizer_iff.mp hg _ hy)
  · rintro ⟨hx,c⟩
    refine ⟨⟨x,hx⟩,mem_centralizer_iff.mpr ?_,rfl⟩
    intro y hy
    apply Subtype.ext
    exact mem_centralizer_iff.mp c _ ⟨y,hy,rfl⟩

theorem Reduced.kernel_mono (h : a.Reduced B) {b : View G Q'} (h' : b.Reduced B)
    (le : b.H ≤ a.H) (contain : a.N ≤ b.H) : a.N ≤ b.N := by
  rw [h'.kernel]
  refine le_inf contain ?_
  rw [h.kernel]
  exact inf_le_right.trans (centralizer_le (residual_mono B le))

theorem Reduced.kill (h : a.Reduced B) {g : a.H} :
    a.q g = 1 ↔ (g:G) ∈ Subgroup.centralizer (residual B a.H : Set G) := by
  rw [← a.zero_of_mem,h.kernel,mem_inf]
  exact and_iff_right g.property

theorem Reduced.nonzero [Nontrivial Q] (h : a.Reduced B) : residual B a.H ≠ ⊥ := by
  intro eq
  have bot : ∀ x : Q, x = 1 := by
    intro x
    obtain ⟨g,rfl⟩ := a.onto x
    apply h.kill.mpr
    rw [eq]
    exact mem_centralizer_iff.mpr fun y hy => by rw [Subgroup.mem_bot.mp hy,one_mul,mul_one]
  obtain ⟨x,hx⟩ := exists_ne (1:Q)
  exact hx (bot x)

theorem Reduced.lifts [Finite Q] (h : a.Reduced B) {U : Subgroup a.H}
    (surj : U.map a.q = ⊤) : residual B (U.map a.H.subtype) = residual B a.H := by
  rw [← residual_map,← residual_subtype B a.H]
  apply congrArg (Subgroup.map a.H.subtype)
  refine le_antisymm (residual_mono B le_top) (perfect_of_image a.q
    (deep_residual B _).perfect (residual_mono B le_top) ?_ h.le)
  rw [residual_map,residual_map,surj,map_top_of_surjective a.q a.onto]

theorem Reduced.trivial_centralizer [Finite Q] (h : a.Reduced B) :
    Subgroup.centralizer (residual B (⊤ : Subgroup Q) : Set Q) = ⊥ :=
  residual_image_centralizer B _ a.onto h

end View
end BabaiDiameter.LogLog
