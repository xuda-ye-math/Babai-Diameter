import BabaiDiameter.LogLog.ShiftSpaceFixedModel

/-! Passing identities between the rational shift model and the finite abelian group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Fixed.Model
open ShiftSpace
variable {M I : Type} [AddCommGroup M] [DecidableEq I] {d : Data M I} {k : ℕ}
  (C : Model d k)

def Read (L : ℕ) (A : Mat k) (f : M →+ M) : Prop :=
  ∀ x χ u w, len u ≤ C.r + L → len w ≤ C.r + 4 * d.Z ^ 77 →
    tor (C.probe x χ u w A) = χ.val (d.a w (d.a u (f x.val)))

def Bound (L : ℕ) (A : Mat k) (δ : ℝ) : Prop :=
  ∀ x χ u w, len u ≤ C.r + L → len w ≤ C.r + 4 * d.Z ^ 77 →
    |C.probe x χ u w A| ≤ δ

theorem word (t : FreeGroup I) (ht : len t ≤ 2 * d.Z ^ 77) :
    C.Read (d.Z ^ 77) (C.T t) (d.a t) ∧ C.Bound (d.Z ^ 77) (C.T t) d.ρ := by
  have h (x : d.X₀) (χ : d.P) (u w : FreeGroup I) (hu : len u ≤ C.r + d.Z ^ 77)
      (hw : len w ≤ C.r + 4 * d.Z ^ 77) :
      |C.probe x χ u w (C.T t)| ≤ d.ρ ∧
      tor (C.probe x χ u w (C.T t)) = χ.val (d.a w (d.a u (d.a t x.val))) := by
    have eq := C.probe_mul x χ u w t 1
    rw [mul_one, C.probe_one] at eq
    have le : len (u * t) ≤ C.r + 4 * d.Z ^ 77 := (len_mul _ _).trans (by omega)
    rw [eq, d.comm u t, ← d.act, ← d.act, ← mul_assoc]
    exact C.pair x χ (u * t) w le hw
  exact ⟨fun x χ u w hu hw => (h x χ u w hu hw).2, fun x χ u w hu hw => (h x χ u w hu hw).1⟩

variable {C} {A B : Mat k} {f g : M →+ M} {L K : ℕ} {δ ε : ℝ}

theorem Read.eval (h : C.Read L A f) (x : d.X₀) (χ : d.P) :
    tor (C.probe x χ 1 1 A) = χ.val (f x.val) := by
  have t := h x χ 1 1 (by rw [len_one]; exact Nat.zero_le _) (by rw [len_one]; exact Nat.zero_le _)
  rwa [d.one, d.one] at t

theorem Read.eq (ha : C.Read L A f) (hb : C.Read K B g) (eq : A = B) : f = g := by
  have sub : AddSubgroup.closure d.X₀ ≤ (f - g).ker := by
    rw [AddSubgroup.closure_le]
    intro x hx
    apply AddMonoidHom.mem_ker.mpr
    rw [AddMonoidHom.sub_apply]
    apply d.sep
    intro χ hc
    rw [map_sub, ← ha.eval ⟨x, hx⟩ ⟨χ, hc⟩, ← hb.eval ⟨x, hx⟩ ⟨χ, hc⟩, eq, sub_self]
  rw [d.gen] at sub
  apply sub_eq_zero.mp
  exact AddMonoidHom.ext fun x => AddMonoidHom.mem_ker.mp (sub (AddSubgroup.mem_top x))

theorem Read.zero (ha : C.Read L A f) (eq : A = 0) : f = 0 := by
  have hz : C.Read 0 0 0 := by
    intro x χ u w _ _
    simp
  exact ha.eq hz eq

theorem Read.vanish (ha : C.Read L A f) (bound : C.Bound L A δ) (small : δ < 1)
    (zero : ∀ x ∈ d.X₀, f x = 0) : A = 0 := by
  apply C.probe_separates
  intro x χ u w hu hw
  have l := hu.trans (Nat.le_add_right _ L)
  have r := hw.trans (Nat.le_add_right _ (4 * d.Z ^ 77))
  apply tor_zero ((bound x χ u w l r).trans_lt small)
  rw [ha x χ u w l r, zero _ x.property, map_zero, map_zero, map_zero]

theorem Read.nonzero (ha : C.Read L A f) (bound : C.Bound L A δ) (small : δ < 1)
    (ne : A ≠ 0) : ∃ x : d.X₀, f x.val ≠ 0 := by
  by_contra! z
  exact ne (ha.vanish bound small (fun x hx => z ⟨x, hx⟩))

theorem Read.norm (ha : C.Read L A f) (bound : C.Bound L A δ) (small : δ < 1 / 2)
    (x : d.X₀) (χ : d.P) : ‖χ.val (f x.val)‖ ≤ δ := by
  have h := bound x χ 1 1 (by rw [len_one]; exact Nat.zero_le _)
    (by rw [len_one]; exact Nat.zero_le _)
  rw [← ha.eval, tor_small (h.trans_lt small)]
  exact h

theorem Read.short (ha : C.Read L A f) (bound : C.Bound L A δ) (small : δ < 1 / 8)
    (x : d.X₀) : d.short (f x.val) ≤ (d.Z : ℝ) ^ 276 :=
  d.test _ fun χ hχ => (ha.norm bound (by linarith) x ⟨χ, hχ⟩).trans_lt small

theorem dimension [Nontrivial M] (C : Model d k) : NeZero k := by
  have h := (C.word 1 (by rw [len_one]; exact Nat.zero_le _)).1
  constructor
  intro eq
  subst k
  have z := h.zero (Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact hx ((d.one x).symm.trans (DFunLike.congr_fun z x))

end BabaiDiameter.LogLog.Fixed.Model
