import BabaiDiameter.LogLog.ShiftSpaceFixedAction

/-! Transfer the sum of translated differences to the finite group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Fixed.Peak
open ShiftSpace

variable {M I : Type} [AddCommGroup M] [DecidableEq I] {d : Data M I} {k : ℕ}
  {C : Model d k} (h : Peak C)

noncomputable def matrix (c : List (FreeGroup I)) (u : FreeGroup I) : Mat k :=
  (c.map C.T).sum * (C.T u - 1) * h.J

def lift (c : List (FreeGroup I)) : M →+ M :=
  (c.map fun v => (d.a v).comp h.F).sum

def delta (c : List (FreeGroup I)) (u : FreeGroup I) : M →+ M :=
  (d.a u).comp (h.lift c) - h.lift c

theorem matrix_cons (v : FreeGroup I) (c : List (FreeGroup I)) (u : FreeGroup I) :
    h.matrix (v :: c) u = (C.T (v * u) * h.J - C.T v * h.J) + h.matrix c u := by
  rw [matrix, matrix, List.map_cons, List.sum_cons, add_mul, add_mul, map_mul, mul_sub,
    mul_one, sub_mul]

theorem delta_cons (v : FreeGroup I) (c : List (FreeGroup I)) (u : FreeGroup I) :
    h.delta (v :: c) u =
      ((d.a (v * u)).comp h.F - (d.a v).comp h.F) + h.delta c u := by
  apply AddMonoidHom.ext
  intro x
  simp only [delta, lift, List.map_cons, List.sum_cons, AddMonoidHom.comp_apply,
    AddMonoidHom.add_apply, AddMonoidHom.sub_apply, d.act, map_add]
  abel

theorem translate {v : FreeGroup I} (hv : len v ≤ d.Z ^ 5) :
    C.Read 0 (C.T v * h.J) ((d.a v).comp h.F) ∧
      C.Bound 0 (C.T v * h.J) ((d.D : ℝ) ^ 34 * d.ρ) := by
  have a : 0 + len v ≤ d.Z ^ 77 := by
    rw [zero_add]
    exact hv.trans (Nat.pow_le_pow_right d.zp (by decide))
  exact ⟨h.read.translate _ a, h.bound.translate _ a⟩

theorem delta_read (c : List (FreeGroup I)) (u : FreeGroup I)
    (support : ∀ v ∈ c, len v + len u ≤ d.Z ^ 5) :
    C.Read 0 (h.matrix c u) (h.delta c u) ∧
      C.Bound 0 (h.matrix c u) (2 * (c.length : ℝ) * ((d.D : ℝ) ^ 34 * d.ρ)) := by
  induction c with
  | nil =>
    constructor <;> intro x χ g w _ _ <;> simp [matrix, delta, lift]
  | cons v c ih =>
    obtain ⟨a, b⟩ := ih fun w hw => support w (List.mem_cons_of_mem v hw)
    have le := support v List.mem_cons_self
    obtain ⟨r, s⟩ := h.translate ((len_mul v u).trans le)
    obtain ⟨p, q⟩ := h.translate ((Nat.le_add_right _ _).trans le)
    rw [h.matrix_cons, h.delta_cons]
    refine ⟨(r.sub p).add a, ?_⟩
    rw [List.length_cons, Nat.cast_add, Nat.cast_one,
      show ∀ z : ℝ, 2 * ((c.length : ℝ) + 1) * z = z + z + 2 * (c.length : ℝ) * z by
        intro z; ring]
    exact (s.sub q).add b

theorem delta_small (c : List (FreeGroup I)) (cost : 2 * c.length ≤ d.Z ^ 2) :
    2 * (c.length : ℝ) * ((d.D : ℝ) ^ 34 * d.ρ) < 1 := by
  have le : 2 * (c.length : ℝ) ≤ (d.Z : ℝ) ^ 2 := by exact_mod_cast cost
  exact (mul_le_mul_of_nonneg_right le (mul_nonneg (by positivity) d.pos.le)).trans_lt
    (d.error.trans (by norm_num))

theorem lift_cost (x : d.X₀) (c : List (FreeGroup I)) (u : FreeGroup I)
    (support : ∀ v ∈ c, len v + len u ≤ d.Z ^ 5) :
    d.short (h.lift c x.val) ≤ (c.length : ℝ) * ((d.Z : ℝ) ^ 276 + 4 * (d.Z : ℝ) ^ 21) := by
  induction c with
  | nil => simp [lift, d.short0]
  | cons v c ih =>
    have le := (Nat.le_add_right _ _).trans (support v List.mem_cons_self)
    have a := (d.tr v le (h.F x.val)).trans (add_le_add_left (h.mark x) _)
    have b := ih fun w hw => support w (List.mem_cons_of_mem v hw)
    change d.short (((d.a v).comp h.F + h.lift c) x.val) ≤ _
    rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm _ ((d.Z : ℝ) ^ 276 + _)]
    exact (d.sub _ _).trans (add_le_add a b)

theorem lift_short (x : d.X₀) (c : List (FreeGroup I)) (u : FreeGroup I)
    (cost : 2 * c.length ≤ d.Z ^ 2) (support : ∀ v ∈ c, len v + len u ≤ d.Z ^ 5) :
    d.short (h.lift c x.val) ≤ (d.Z : ℝ) ^ 280 := by
  have le : (c.length : ℝ) ≤ (d.Z : ℝ) ^ 2 :=
    by exact_mod_cast (show c.length ≤ d.Z ^ 2 by omega)
  exact (h.lift_cost x c u support).trans
    ((mul_le_mul_of_nonneg_right le (by positivity)).trans d.translated_cost)

end BabaiDiameter.LogLog.Fixed.Peak
