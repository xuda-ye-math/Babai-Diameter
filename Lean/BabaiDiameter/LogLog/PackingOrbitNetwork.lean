import BabaiDiameter.LogLog.PackingOrbitRelation

/-! The orbits of swaps along edges are the components of the
subdegree relation. The original action permutes the components. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Orbit
open Equiv Subgroup Depth.Normalizer
variable {I : Type} [DecidableEq I] {K : Subgroup (Perm I)} {r : ℕ}

def network (K : Subgroup (Perm I)) (r : ℕ) :=
  Subgroup.closure {u : Perm I | ∃ x y, Near K r x y ∧ u = swap x y}

theorem Near.inside {x y : I} (h : Near K r x y) :
    y ∈ block (network K r) x :=
  ⟨swap x y,subset_closure ⟨x,y,h,rfl⟩,swap_apply_left x y⟩

private theorem conjugate {g u : Perm I} (hg : g ∈ K) (hu : u ∈ network K r) :
    g*u*g⁻¹ ∈ network K r := by
  have map : (network K r).map (MulAut.conj g).toMonoidHom ≤ network K r := by
    unfold network
    rw [MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨_,⟨x,y,h,rfl⟩,rfl⟩
    exact ⟨g x,g y,h.map hg,by
      change g * swap x y * g⁻¹ = _
      rw [mul_swap_eq_swap_mul,mul_inv_cancel_right]⟩
  exact map (mem_map.mpr ⟨u,hu,rfl⟩)

theorem normalized (K : Subgroup (Perm I)) (r : ℕ) :
    K ≤ Subgroup.normalizer (network K r : Set (Perm I)) := by
  intro g hg
  apply mem_normalizer_iff.mpr
  intro u
  exact ⟨conjugate hg,fun h => by
    simpa only [inv_inv,inv_mul_cancel_left,inv_mul_cancel_right,mul_assoc,
      inv_mul_cancel,mul_one] using conjugate (K.inv_mem hg) h⟩

theorem closed_cut {A : Set I} (closed : ∀ x y, Near K r x y → (x ∈ A ↔ y ∈ A)) :
    network K r ≤ keep A := by
  apply (closure_le _).mpr
  rintro _ ⟨x,y,h,rfl⟩
  intro z
  exact Iff.of_eq (apply_swap_eq_self (v := fun t => t ∈ A) (propext (closed _ _ h)) z)

def componentAction (K : Subgroup (Perm I)) (r : ℕ) :
    K →* Perm (parts (network K r)) :=
  (onParts (network K r)).comp (inclusion (normalized K r))

theorem action_kernel {g : Perm I}
    (h : g ∈ (componentAction K r).ker.map K.subtype) (x : I) :
    g x ∈ block (network K r) x := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp h
  let N := network K r
  have e : part N (u.val x) = part N x :=
    (apply_part (inclusion (normalized K r) u) x).symm.trans
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp hu) (part N x))
  have same : block N (u.val x) = block N x := congrArg Subtype.val e
  rw [← show block (network K r) (K.subtype u x) = block (network K r) x from same]
  exact Depth.Normalizer.refl _ _

theorem fewer [Finite I] (least : Least K r) :
    Nat.card (parts (network K r)) * 2 ≤ Nat.card I := by
  let N := network K r
  have two (A : parts N) : ∃ x y : I, part N x = A ∧ part N y = A ∧ x ≠ y := by
    obtain ⟨x,rfl⟩ := Set.rangeFactorization_surjective (f := block N) A
    obtain ⟨y,ne,e⟩ := least.at_point x
    have h : Near K r x y := e.le
    exact ⟨x,y,rfl,Subtype.ext (block_eq h.inside),ne⟩
  choose x y hx hy ne using two
  let f (w : parts N × Bool) := if w.2 then x w.1 else y w.1
  have base (w : parts N × Bool) : part N (f w) = w.1 := by
    unfold f
    split
    · exact hx _
    · exact hy _
  have inj : Function.Injective f := by
    rintro ⟨A,a⟩ ⟨B,b⟩ eq
    have e : A = B := (base (A,a)).symm.trans ((congrArg (part N) eq).trans (base (B,b)))
    subst B
    cases a <;> cases b <;> simp [f,ne,Ne.symm (ne A)] at eq ⊢
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at h
  exact h

end BabaiDiameter.LogLog.Packing.Orbit
