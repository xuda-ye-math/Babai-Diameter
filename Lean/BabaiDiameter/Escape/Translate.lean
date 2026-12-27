import BabaiDiameter.Motion.Simultaneous

/-! Left translates and stabilization over an arbitrary field. -/
set_option autoImplicit false
namespace BabaiDiameter.Escape
open Module Submodule
variable {G K : Type*} [Group G] [Field K]

def shift (g : G) (f : G → K) (x : G) := f (g*x)

def Preserves (W : Submodule K (G → K)) (g : G) : Prop :=
  ∀ f ∈ W, shift g f ∈ W

omit [Field K] in
theorem identity (f : G → K) : shift 1 f = f := by
  ext x
  rw [shift,one_mul]

omit [Field K] in
theorem product (g h : G) (f : G → K) :
    shift (g*h) f = shift h (shift g f) := by
  ext x
  rw [shift,shift,shift,mul_assoc]

theorem Preserves.mul {W : Submodule K (G → K)} {g h : G}
    (pg : Preserves W g) (ph : Preserves W h) : Preserves W (g*h) := by
  intro f hf
  rw [product]
  exact ph _ (pg f hf)

theorem all_shifts {W : Submodule K (G → K)} {S : Finset G}
    (gen : Subgroup.closure (S : Set G) = ⊤)
    (base : ∀ s ∈ S, Preserves W s ∧ Preserves W s⁻¹) (g : G) : Preserves W g := by
  have mem : g ∈ Subgroup.closure (S : Set G) := by rw [gen]; trivial
  suffices Preserves W g ∧ Preserves W g⁻¹ from this.1
  induction mem using Subgroup.closure_induction with
  | mem x hx => exact base _ hx
  | one =>
    have once : Preserves W 1 := fun f hf => (identity f).symm ▸ hf
    rw [inv_one]
    exact ⟨once,once⟩
  | mul x y _ _ a b =>
    rw [mul_inv_rev]
    exact ⟨a.1.mul b.1,b.2.mul a.2⟩
  | inv x _ a =>
    rw [inv_inv]
    exact a.symm

theorem span_preserved {A : Set (G → K)} {s : G}
    (on : ∀ f ∈ A, shift s f ∈ span K A) : Preserves (span K A) s := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf => exact on f hf
  | zero => exact zero_mem _
  | add f g _ _ p q => exact add_mem p q
  | smul c f _ h => exact (span K A).smul_mem c h

omit [Group G] in
theorem vanish {A : Set (G → K)} {x : G} (zero : ∀ f ∈ A, f x = 0)
    {f : G → K} (hf : f ∈ span K A) : f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact zero _ hf
  | zero => rfl
  | add f g _ _ p q => rw [Pi.add_apply,p,q,add_zero]
  | smul c f _ h => rw [Pi.smul_apply,h,smul_zero]

end BabaiDiameter.Escape
