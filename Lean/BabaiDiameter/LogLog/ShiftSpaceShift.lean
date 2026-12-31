import BabaiDiameter.LogLog.ShiftSpaceStable

/-! Each letter shifts rows to the right and columns to the left. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShiftSpace
open Matrix
variable {M I A : Type}

def post (x : A × FreeGroup I) (s : FreeGroup I) := (x.1, x.2 * s)
def pre (s : FreeGroup I) (x : A × FreeGroup I) := (x.1, s * x.2)

theorem post_mul (x : A × FreeGroup I) (s t : FreeGroup I) :
    post (post x s) t = post x (s * t) := by simp [post, mul_assoc]

theorem pre_mul (x : A × FreeGroup I) (s t : FreeGroup I) :
    pre s (pre t x) = pre (s * t) x := by simp [pre, mul_assoc]

variable [AddCommGroup M] [Finite M] [DecidableEq I] {d : Input M I} {n : ℕ}

theorem entry_shift (x : d.Row) (c : d.Col) (s : FreeGroup I) :
    d.entry (post x s) c = d.entry x (pre s c) := by
  rw [d.eval, d.eval]
  simp only [post, pre, mul_assoc]

namespace Block

noncomputable def step (B : Block d n) (s : FreeGroup I) : Matrix (Fin n) (Fin n) ℚ :=
  of fun i => B.coords (post (B.row i) s)

theorem step_one (B : Block d n) : B.step 1 = 1 := by
  ext i j
  have eq : post (B.row i) 1 = B.row i := by simp [post]
  rw [step, of_apply, eq, B.coords_row]

theorem step_swap (B : Block d n) (s t : FreeGroup I) : B.step (s * t) = B.step (t * s) := by
  ext i j
  have eq : B.raw (post (B.row i) (s * t)) = B.raw (post (B.row i) (t * s)) := by
    funext k
    simp only [raw, d.eval, post, d.act]
    rw [d.comm t s]
  rw [step, step, of_apply, of_apply, coords, coords, eq]

namespace Stable
variable {B : Block d n} (h : B.Stable)
include h

theorem column {s : FreeGroup I} (hs : len s ≤ 1) (c : d.Col)
    (hc : len c.2 ≤ d.radius (n + 1)) :
    B.step s *ᵥ B.value c = B.value (pre s c) := by
  funext i
  have le : len (post (B.row i) s).2 ≤ d.radius (n + 1) :=
    (len_mul _ _).trans ((Nat.add_le_add (B.rows i) (hs.trans (by decide))).trans (d.room n))
  exact (h _ _ le hc).trans (entry_shift _ _ _)

theorem row {s : FreeGroup I} (hs : len s ≤ 1) (x : d.Row)
    (hx : len x.2 + 1 ≤ d.radius (n + 1)) :
    B.coords x ᵥ* B.step s = B.coords (post x s) := by
  apply B.separate
  intro j
  have hc := B.cols j
  have space := d.room n
  have hl : len (pre s (B.col j)).2 ≤ d.radius (n + 1) :=
    (len_mul _ _).trans (by omega)
  have hr : len (post x s).2 ≤ d.radius (n + 1) :=
    (len_mul _ _).trans (by omega)
  rw [← dotProduct_mulVec, h.column hs _ (by omega), h x _ (by omega) hl,
    h _ _ hr (by omega), entry_shift]

theorem mul {s t : FreeGroup I} (hs : len s ≤ 1) (ht : len t ≤ 1) :
    B.step (s * t) = B.step s * B.step t := by
  ext i j
  have le : len (post (B.row i) s).2 + 1 ≤ d.radius (n + 1) := by
    have a : len (post (B.row i) s).2 ≤ d.radius n + 1 :=
      (len_mul _ _).trans (Nat.add_le_add (B.rows i) hs)
    exact (Nat.succ_le_succ a).trans (d.room n)
  have eq := h.row ht _ le
  rw [post_mul] at eq
  exact congrFun eq.symm j

theorem commute {s t : FreeGroup I} (hs : len s ≤ 1) (ht : len t ≤ 1) :
    Commute (B.step s) (B.step t) :=
  (h.mul hs ht).symm.trans ((B.step_swap s t).trans (h.mul ht hs))

end Stable
end Block
end BabaiDiameter.LogLog.ShiftSpace
