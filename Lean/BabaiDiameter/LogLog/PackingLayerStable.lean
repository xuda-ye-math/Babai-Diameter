import BabaiDiameter.LogLog.PackingLayerTree

/-! Choose an interval on which short centralizers stabilize. The centralizer
of the largest test radius is still preserved on short elements. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing
open Subgroup
open scoped Classical commutatorElement

namespace Ladder
variable {G : Type} [Group G] {H K : Subgroup G} {V : BallSystem G}
  {m t : ℕ} {a u v s r : ℝ} {x y g : G}

def budget (t m : ℕ) (v : ℝ) : ℝ := ((t:ℝ)+1)*(m+1)*10000*v

theorem enough (lo : 10 ≤ v) : 2 ≤ budget t m v := by
  have t0 := Nat.cast_nonneg (α := ℝ) t
  have m0 := Nat.cast_nonneg (α := ℝ) m
  have e : 1 ≤ ((t:ℝ)+1)*(m+1) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [t0]) (by linarith only [m0])
  unfold budget
  linarith only [lo,mul_le_mul_of_nonneg_right e (by linarith only [lo] : 0 ≤ v)]

def Stable (V : BallSystem G) (H : Subgroup G) (t : ℕ) (a v s : ℝ) : Prop :=
  ∀ y ∈ V.sets s, y ∈ centralizer (tree V H t a) →
    y ∈ centralizer (tree V H t (a+100*v))

theorem stable (H : Subgroup G) (lo : 10 ≤ v) (room : budget (t+1) m v ≤ u) (us : u ≤ s)
    (cost : (4:ℝ)^t*s ≤ r) (short : ShortChains (V.sets r:Set G) m) :
    ∃ a : ℝ, budget t m v ≤ a ∧ a+100*v ≤ u ∧ Stable V H t a v s := by
  let w := fun i : Fin m => budget t m v + (i.val:ℝ)*(100*v)
  have vn : 0 ≤ v := by linarith only [lo]
  have small (i : Fin m) : budget t m v ≤ w i := le_add_of_nonneg_right (by positivity)
  have range (i : Fin m) : w i + 100*v ≤ u := by
    refine le_trans ?_ room
    have le : (i.val:ℝ) ≤ m := Nat.cast_le.mpr i.isLt.le
    have f := mul_le_mul_of_nonneg_right le vn
    have b := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) vn
    simp only [w,budget,Nat.cast_succ]
    linarith only [f,b,vn]
  have move (i j : Fin m) (h : i < j) : w i + 100*v ≤ w j := by
    have le : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    simp only [w]
    linarith only [mul_le_mul_of_nonneg_right le vn]
  by_contra no
  have bad (i : Fin m) : ∃ y ∈ V.sets s, y ∈ centralizer (tree V H t (w i)) ∧
      ∃ x ∈ tree V H t (w i+100*v), ¬Commute x y := by
    have fail : ¬Stable V H t (w i) v s := fun h => no ⟨_,small i,range i,h⟩
    unfold Stable at fail
    push Not at fail
    obtain ⟨y,hy,good,neg⟩ := fail
    rw [mem_centralizer_iff] at neg
    push Not at neg
    exact ⟨y,hy,good,neg⟩
  choose y hy pass x hx fail using bad
  apply short
  refine ⟨x,y,?_,fail,?_⟩
  · intro i
    have pos := le_trans (by norm_num : (0:ℝ) ≤ 2)
      ((enough lo).trans (small i))
    have len := (range i).trans us
    have sn := (add_nonneg pos (by positivity : 0 ≤ 100*v)).trans len
    have sr := (le_mul_of_one_le_left sn (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans cost
    exact ⟨V.mono ((mul_le_mul_of_nonneg_left len (by positivity : 0 ≤ (4:ℝ)^t)).trans cost)
      (radius (by positivity) (hx i)),V.mono sr (hy i)⟩
  · intro i j h
    exact mem_centralizer_iff.mp (pass j) _ (mono le_rfl (move _ _ h) (hx i))

def next (V : BallSystem G) (H : Subgroup G) (t : ℕ) (a v : ℝ) : Subgroup G :=
  H ⊓ centralizer (tree V H t (a+16*v))

theorem enters (st : Stable V H t a v s) (vn : 0 ≤ v)
    (hx : x ∈ V.sets s) (h : x ∈ H) (pass : x ∈ centralizer (tree V H t a)) :
    x ∈ next V H t a v := by
  refine ⟨h,?_⟩
  exact centralizer_le (mono le_rfl (by linarith only [vn] : a+16*v ≤ a+100*v)) (st x hx pass)

theorem advance (pre : Preserved V v s H) (st : Stable V H t a v s) (vn : 0 ≤ v)
    (an : 0 ≤ a) (room : a+100*v ≤ s) : Preserved V v s (next V H t a v) := by
  intro g hg x hx h
  have first : x ∈ centralizer (tree V H t a) :=
    centralizer_le (mono le_rfl (le_add_of_nonneg_right (by positivity : 0 ≤ 16*v))) h.2
  refine ⟨pre g hg x hx h.1,mem_centralizer_iff.mpr ?_⟩
  intro z hz
  have lifted := shift pre vn (by linarith only [room,vn] : a+16*v ≤ s)
    (by positivity) (V.inv hg) hz
  have commute : Commute (g⁻¹*z*(g⁻¹)⁻¹) x :=
    mem_centralizer_iff.mp (st _ hx first) _
      (mono le_rfl (by linarith only [vn] : a+16*v+v ≤ a+100*v) lifted)
  have out := commute.conj g
  rwa [show g*(g⁻¹*z*(g⁻¹)⁻¹)*g⁻¹ = z by group] at out

end Ladder

end BabaiDiameter.LogLog.Packing
