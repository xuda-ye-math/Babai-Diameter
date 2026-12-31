import BabaiDiameter.LogLog.QuantumBlocksCompression

/-! A translated grid on an interval. Nearby points separate for at
most one of the equally spaced translations. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

namespace Cluster

variable {I J K A : Type} {m d : ℝ}

variable {n : ℕ} {x y : ℝ}

def shift (m : ℝ) (r : Fin n) (x : ℝ) : ℝ := m*(x+1)+(r.val:ℝ)/n

def tick (m : ℝ) (r : Fin n) (x : ℝ) := ⌊shift m r x⌋₊

theorem shift_ge (mp : 0 < m) (r : Fin n) (hx : |x| ≤ 1) :
    (tick m r x:ℝ) ≤ shift m r x := by
  apply Nat.floor_le
  have h : 0 ≤ x+1 := by linarith only [(abs_le.mp hx).1]
  unfold shift
  positivity

theorem shift_lt (m : ℝ) (r : Fin n) (x : ℝ) :
    shift m r x < (tick m r x:ℝ)+1 := Nat.lt_floor_add_one _

theorem tick_lt (mp : 1 ≤ m) (r : Fin n) (hx : |x| ≤ 1) :
    tick m r x < ⌈4*m⌉₊ := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt r.isLt)
  have c : (r.val:ℝ)/n < 1 := (div_lt_one np).mpr (Nat.cast_lt.mpr r.isLt)
  apply Nat.cast_lt (α:=ℝ) |>.mp
  apply (shift_ge (zero_lt_one.trans_le mp) r hx).trans_lt
  apply lt_of_lt_of_le _ (Nat.le_ceil _)
  unfold shift
  linarith only [mp,c,mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (zero_le_one.trans mp)]

theorem tick_close (mp : 0 < m) {r : Fin n} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (eq : tick m r x = tick m r y) : (x-y)^2 ≤ (1/m)^2 := by
  have l := shift_ge mp r hx
  have h := shift_lt m r x
  rw [eq] at l h
  have l' := shift_ge mp r hy
  have h' := shift_lt m r y
  unfold shift at l h l' h'
  apply sq_le_sq'
  · rw [← neg_div,div_le_iff₀ mp]
    linarith only [l,h']
  rw [le_div_iff₀ mp]
  linarith only [l',h]

theorem shift_spacing {r s : Fin n} (rs : r < s) :
    shift m r x + 1/(n:ℝ) ≤ shift m s x ∧
      shift m s x + 1/(n:ℝ) ≤ shift m r x+1 := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt r.isLt)
  have c : (r.val:ℝ)+1 ≤ s.val := by exact_mod_cast (Nat.succ_le_of_lt rs)
  have h : (s.val:ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt s.isLt)
  unfold shift
  constructor
  · linarith only [div_le_div_of_nonneg_right c np.le,add_div (r.val:ℝ) 1 n]
  have b : (s.val:ℝ)/n+1/n ≤ 1 := by rw [← add_div]; exact (div_le_one np).mpr h
  linarith only [b, show 0 ≤ (r.val:ℝ)/n by positivity]

theorem edge_unique (mp : 0 < m) (hx : |x| ≤ 1) {r s : Fin n} (rs : r < s)
    (a : shift m r x < (tick m r x:ℝ)+1/n)
    (b : shift m s x < (tick m s x:ℝ)+1/n) : False := by
  obtain ⟨low,high⟩ := shift_spacing (m:=m) (x:=x) rs
  have lt : tick m r x < tick m s x := Nat.cast_lt (α:=ℝ) |>.mp
    (by linarith only [low,b,shift_ge mp r hx])
  have step : (tick m r x:ℝ)+1 ≤ tick m s x := by exact_mod_cast Nat.succ_le_of_lt lt
  linarith only [high,a,step,shift_ge mp s hx]

theorem edge (mp : 0 < m) {r : Fin n} (xy : x ≤ y)
    (near : m*(y-x) < 1/(n:ℝ)) (diff : tick m r x ≠ tick m r y) :
    shift m r y < (tick m r y:ℝ)+1/n := by
  have h : shift m r x ≤ shift m r y := by
    unfold shift
    linarith only [mul_le_mul_of_nonneg_left xy mp.le]
  have ne : tick m r x < tick m r y := lt_of_le_of_ne (Nat.floor_mono h) diff
  have le : (tick m r x:ℝ)+1 ≤ tick m r y := by exact_mod_cast Nat.succ_le_of_lt ne
  have low := shift_lt m r x
  unfold shift at low ⊢
  linarith only [low,le,near]

theorem one_edge (mp : 0 < m) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (near : m*|x-y| < 1/(n:ℝ)) {r s : Fin n} (rs : r < s)
    (dr : tick m r x ≠ tick m r y) (ds : tick m s x ≠ tick m s y) : False := by
  rcases le_total x y with e | e
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)] at near
    exact edge_unique mp hy rs (edge mp e near dr) (edge mp e near ds)
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at near
  exact edge_unique mp hx rs (edge mp e near (Ne.symm dr)) (edge mp e near (Ne.symm ds))

end Cluster
end BabaiDiameter.LogLog.Quantum
