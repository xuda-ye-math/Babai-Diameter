import BabaiDiameter.Length.Soluble

/-! Central layers of a representation of a normal subgroup. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Filtration

open Module Submodule Eigen
open scoped commutatorElement

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
  (ρ : G →* (V ≃ₗ[K] V))

def factor {E : Submodule K V} (h : Invariant ρ E) : G →* ((V ⧸ E) ≃ₗ[K] (V ⧸ E)) where
  toFun g := Submodule.Quotient.equiv E E (ρ g) (h g)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective E v
    change Submodule.Quotient.mk (ρ 1 x) = Submodule.Quotient.mk x
    rw [map_one]
    rfl
  map_mul' a b := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective E v
    change Submodule.Quotient.mk (ρ (a*b) x) = Submodule.Quotient.mk (ρ a (ρ b x))
    rw [map_mul]
    rfl

variable (D : Subgroup G)

def lift (E : Submodule K V) : Submodule K V where
  carrier := {v | ∀ g ∈ D, ρ g v - v ∈ E}
  zero_mem' g _ := by simp
  add_mem' {v w} hv hw g hg := by
    change ρ g (v+w) - (v+w) ∈ E
    rw [map_add,add_sub_add_comm]
    exact E.add_mem (hv g hg) (hw g hg)
  smul_mem' a v hv g hg := by
    change ρ g (a • v) - a • v ∈ E
    rw [map_smul,← smul_sub]
    exact E.smul_mem a (hv g hg)

theorem le_lift {E : Submodule K V} (h : Invariant ρ E) : E ≤ lift ρ D E :=
  fun _ hv g _ => E.sub_mem (h.mem g hv) hv

theorem lift_stable [D.Normal] {E : Submodule K V} (h : Invariant ρ E) :
    Invariant ρ (lift ρ D E) := by
  apply invariant_of
  intro a x hx g hg
  have i := h.mem a (hx (a⁻¹*g*a) (Subgroup.Normal.conj_mem' ‹D.Normal› g hg a))
  rw [map_sub,← mul_apply_eq_comp,← map_mul,← mul_assoc,mul_inv_cancel_left,map_mul] at i
  exact i

def layer : ℕ → Submodule K V
  | 0 => ⊥
  | n+1 => lift ρ D (layer n)

theorem stable [D.Normal] (n : ℕ) : Invariant ρ (layer ρ D n) := by
  induction n with
  | zero =>
    apply invariant_of
    simp [layer]
  | succ n ih => exact lift_stable ρ D ih

theorem mono [D.Normal] : Monotone (layer ρ D) :=
  monotone_nat_of_le_succ fun n => le_lift ρ D (stable ρ D n)

def lowers (E : Submodule K V) {F : Submodule K V} (h : Invariant ρ F) : Subgroup G where
  carrier := {g | ∀ v ∈ F, ρ g v - v ∈ E}
  one_mem' v _ := by simp
  mul_mem' {a b} ha hb v hv := by
    have sa := ha _ (h.mem b hv)
    have sb := hb v hv
    change ρ (a*b) v - v ∈ E
    rw [map_mul,mul_apply_eq_comp,← sub_add_sub_cancel (ρ a (ρ b v)) (ρ b v) v]
    exact E.add_mem sa sb
  inv_mem' {a} ha v hv := by
    have k := ha _ (h.mem a⁻¹ hv)
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one] at k
    simpa using E.neg_mem k

theorem doubles {E F J : Submodule K V} (h : Invariant ρ F) (k : Invariant ρ J)
    {A : Subgroup G} (ef : A ≤ lowers ρ E h) (fj : A ≤ lowers ρ F k) :
    ⁅A,A⁆ ≤ lowers ρ E k := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb v hv
  let z := ρ (b*a)⁻¹ v
  have hz : z ∈ J := k.mem _ hv
  have x := ef ha _ (fj hb z hz)
  have y := ef hb _ (fj ha z hz)
  have id : ρ b (ρ a z) = v := by
    unfold z
    rw [← mul_apply_eq_comp,← map_mul,← mul_apply_eq_comp,← map_mul,
      mul_inv_cancel,map_one]
    rfl
  have eq : ρ ⁅a,b⁆ v = ρ a (ρ b z) := by
    unfold z
    rw [← mul_apply_eq_comp,← map_mul,← mul_apply_eq_comp,← map_mul,
      commutatorElement_def,mul_inv_rev,mul_assoc (a*b)]
  change ρ ⁅a,b⁆ v - v ∈ E
  have i := E.sub_mem x y
  rw [map_sub,map_sub,id] at i
  rw [eq]
  convert i using 1
  abel

theorem displacement (i j k : ℕ) :
    Subgroup.derivedSeries G (i+j) ≤ lowers ρ (layer ρ (Subgroup.derivedSeries G i) k)
      (stable ρ (Subgroup.derivedSeries G i) (k + 2^j)) := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero,Nat.add_zero]
    intro g hg v hv
    exact hv g hg
  | succ j ih =>
    rw [← Nat.add_assoc,Subgroup.derivedSeries_succ,pow_succ,mul_two,← Nat.add_assoc]
    exact doubles ρ _ _ (ih k) (ih (k+2^j))

end BabaiDiameter.LogLog.Filtration
