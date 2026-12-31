import BabaiDiameter.LogLog.Motion
import BabaiDiameter.InnerKernel.Image

/-! A quotient of a subgroup and its action on the right cosets of the
kernel in the original group. We use inversion to index right cosets. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Subgroup Function
open scoped Classical
universe u v

structure View (G : Type u) (Q : Type v) [Group G] [Group Q] where
  H : Subgroup G
  q : H →* Q
  onto : Surjective q

namespace View
variable {G Q Q' : Type*} [Group G] [Group Q] [Group Q'] (a : View G Q)

def N := a.q.ker.map a.H.subtype

abbrev I := G ⧸ a.N

def label (x : G) : a.I := QuotientGroup.mk x⁻¹

theorem all_labels : Surjective a.label :=
  QuotientGroup.mk_surjective.comp (Equiv.inv G).surjective

theorem same (x y : G) : a.label x = a.label y ↔ x*y⁻¹ ∈ a.N := by
  unfold label
  rw [QuotientGroup.eq,inv_inv]

theorem zero_of_mem {g : a.H} : (g:G) ∈ a.N ↔ a.q g = 1 := by
  constructor
  · rintro ⟨k,m,e⟩
    have : k = g := a.H.subtype_injective e
    exact this ▸ MonoidHom.mem_ker.mp m
  · exact fun h => ⟨g,MonoidHom.mem_ker.mpr h,rfl⟩

theorem label_eq (h k : a.H) (eq : a.q h = a.q k) {x y : G} (e : a.label x = a.label y) :
    a.label ((h:G)*x) = a.label ((k:G)*y) := by
  obtain ⟨z,hz,ez⟩ := (a.same x y).mp e
  apply (a.same _ _).mpr
  refine ⟨h*z*k⁻¹, MonoidHom.mem_ker.mpr ?_,?_⟩
  · rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hz,mul_one,eq,mul_inv_cancel]
  · rw [map_mul,map_mul,map_inv,ez,mul_inv_rev]
    simp only [coe_subtype,mul_assoc]

def shift (t : Q) (i : a.I) : a.I :=
  a.label ((surjInv a.onto t : a.H).val * surjInv a.all_labels i)

theorem shift_label (h : a.H) (x : G) :
    a.shift (a.q h) (a.label x) = a.label ((h:G)*x) :=
  a.label_eq _ _ (rightInverse_surjInv a.onto _) (rightInverse_surjInv a.all_labels _)

theorem shift_one (i : a.I) : a.shift 1 i = i := by
  obtain ⟨x,rfl⟩ := a.all_labels i
  rw [← map_one a.q,a.shift_label,coe_one,one_mul]

theorem shift_mul (t u : Q) (i : a.I) : a.shift (t*u) i = a.shift t (a.shift u i) := by
  obtain ⟨h,rfl⟩ := a.onto t
  obtain ⟨k,rfl⟩ := a.onto u
  obtain ⟨x,rfl⟩ := a.all_labels i
  rw [← map_mul,a.shift_label,a.shift_label,a.shift_label,coe_mul,mul_assoc]

def action : Q →* Equiv.Perm a.I where
  toFun t :=
    { toFun := a.shift t
      invFun := a.shift t⁻¹
      left_inv := fun i => by rw [← a.shift_mul,inv_mul_cancel,a.shift_one]
      right_inv := fun i => by rw [← a.shift_mul,mul_inv_cancel,a.shift_one] }
  map_one' := Equiv.Perm.ext a.shift_one
  map_mul' t u := Equiv.Perm.ext (a.shift_mul t u)

theorem action_label (h : a.H) (x : G) :
    a.action (a.q h) (a.label x) = a.label ((h:G)*x) := a.shift_label h x

theorem key {x y : G} {t : Q} (h : a.action t (a.label x) = a.label y) :
    ∃ k : a.H, (k:G) = y*x⁻¹ ∧ a.q k = t := by
  obtain ⟨g,rfl⟩ := a.onto t
  rw [a.action_label] at h
  obtain ⟨z,hz,ez⟩ := (a.same _ _).mp h.symm
  refine ⟨z*g,?_,by rw [map_mul,MonoidHom.mem_ker.mp hz,one_mul]⟩
  change a.H.subtype z * (g:G) = _
  rw [ez,mul_inv_rev,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]

variable [Fintype G]

def balls (V : BallSystem G) : BallSystem Q := InnerKernel.image (V.restrict a.H) a.q

theorem mem_balls {V : BallSystem G} {x : Q} {t : ℝ} :
    x ∈ (a.balls V).sets t ↔ ∃ h : a.H, (h:G) ∈ V.sets t ∧ a.q h = x := by
  simp only [balls,InnerKernel.mem_image,BallSystem.mem_restrict]

end View
end BabaiDiameter.LogLog
