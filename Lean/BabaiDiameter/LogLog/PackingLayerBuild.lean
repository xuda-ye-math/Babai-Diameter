import BabaiDiameter.LogLog.PackingLayerStable

/-! Assemble the tests by descending induction on the remaining tree height.
The next subgroup centralizes the entire outer layer at radius sixteen. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing
open Subgroup
open scoped Classical commutatorElement

namespace Ladder
variable {G : Type} [Group G] {H K : Subgroup G} {V : BallSystem G}
  {m t : ℕ} {a u v s r : ℝ} {x y g : G}

structure Family (V : BallSystem G) (H : Subgroup G) (v r : ℝ) (B : ℕ → Set G) : Prop where
  basic : ∀ l ≤ 16, 1 ∈ B l ∧ (∀ z ∈ B l, z ∈ H ∧ z ∈ V.sets r) ∧ ∀ z ∈ B l, z⁻¹ ∈ B l
  conj : ∀ l < 16, ∀ g ∈ V.sets (v/2), ∀ z ∈ B l, g*z*g⁻¹ ∈ B (l+1)
  central : ∀ x ∈ B 16, ∀ y ∈ B 16, ∀ z ∈ B 16, Commute ⁅x,y⁆ z
  pairs : ∀ x ∈ V.sets 2, x ∈ H → (∀ a ∈ B 0, Commute x a) →
    ∀ y ∈ V.sets 2, y ∈ H → (∀ a ∈ B 0, Commute y a) → Commute x y

def Guard (V : BallSystem G) (H : Subgroup G) (t : ℕ) (u : ℝ) : Prop :=
  ∀ x ∈ tree V H t u, ∀ y ∈ H, Commute x y

theorem guard_next (ua : u ≤ a) (vn : 0 ≤ v) :
    Guard V (next V H t a v) t u := by
  intro x hx y hy
  exact mem_centralizer_iff.mp hy.2 _
    (mono inf_le_left (ua.trans (le_add_of_nonneg_right (by positivity))) hx)

theorem across {C : ℕ → Set G} (fam : Family V (next V H t a v) v r C)
    (hx : x ∈ C 16) (hy : y ∈ tree V H t (a+16*v)) : Commute y x :=
  mem_centralizer_iff.mp ((fam.basic _ le_rfl).2.1 _ hx).1.2 _ hy

theorem combined {C : ℕ → Set G} (fam : Family V (next V H t a v) v r C)
    (guard : Guard V H (t+1) u) (au : a+16*v ≤ u)
    (x : G) (hx : x ∈ C 16 ∪ tree V H t (a+16*v))
    (y : G) (hy : y ∈ C 16 ∪ tree V H t (a+16*v))
    (z : G) (hz : z ∈ C 16 ∪ tree V H t (a+16*v)) : Commute ⁅x,y⁆ z := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rcases hz with hz | hz
    · exact fam.central x hx y hy z hz
    · exact commute (across fam hx hz).symm (across fam hy hz).symm
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr (across fam hx hy).eq.symm]
    exact Commute.one_left _
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr (across fam hy hx).eq]
    exact Commute.one_left _
  · refine guard _ (step.mpr ⟨x,mono le_rfl au hx,y,mono le_rfl au hy,rfl⟩) _ ?_
    rcases hz with hz | hz
    · exact ((fam.basic _ le_rfl).2.1 _ hz).1.1
    · exact member hz

theorem assemble {C : ℕ → Set G} (fam : Family V (next V H t a v) v r C)
    (guard : Guard V H (t+1) u) (pre : Preserved V v s H)
    (st : Stable V H t a v s) (lo : 2 ≤ a) (vn : 0 ≤ v)
    (room : a+100*v ≤ u) (us : u ≤ s) (cost : (4:ℝ)^t*s ≤ r) :
    Family V H v r (fun l => C l ∪ tree V H t (a+l*v)) := by
  have an : 0 ≤ a := le_trans (by norm_num) lo
  have sm (l : ℕ) (hl : l ≤ 16) : a + l*v ≤ s := by
    have f : (l:ℝ) ≤ 100 := by exact_mod_cast (show l ≤ 100 by omega)
    linarith only [room,us,mul_le_mul_of_nonneg_right f vn]
  constructor
  · intro l hl
    obtain ⟨id,sub,inv⟩ := fam.basic l hl
    refine ⟨Or.inl id,?_,?_⟩
    · intro z hz
      rcases hz with hz | hz
      · exact ⟨(sub z hz).1.1,(sub z hz).2⟩
      · have paid := (mul_le_mul_of_nonneg_left (sm l hl)
          (by positivity : 0 ≤ (4:ℝ)^t)).trans cost
        exact ⟨member hz,V.mono paid (radius (by positivity) hz)⟩
    · intro z hz
      exact hz.elim (fun h => Or.inl (inv z h)) (fun h => Or.inr (symmetric h))
  · intro l hl g hg z hz
    rcases hz with hz | hz
    · exact Or.inl (fam.conj l hl g hg z hz)
    · right
      rw [Nat.cast_succ,show a+((l:ℝ)+1)*v = a+l*v+v by ring]
      exact shift pre vn (sm _ hl.le) (by positivity) hg hz
  · intro x hx y hy z hz
    simp only [Nat.cast_ofNat] at hx hy hz
    exact combined fam guard (by linarith only [vn,room]) x hx y hy z hz
  · have enter (x : G) (hx : x ∈ V.sets 2) (hh : x ∈ H)
        (pass : ∀ z ∈ C 0 ∪ tree V H t (a+(↑(0:ℕ):ℝ)*v), Commute x z) :
        x ∈ next V H t a v := by
      simp only [Nat.cast_zero,zero_mul,add_zero] at pass
      exact enters st vn (V.mono (by linarith only [lo,vn,room,us]) hx) hh
        (mem_centralizer_iff.mpr fun z hz => (pass z (Or.inr hz)).eq.symm)
    intro x hx kx px y hy ky py
    exact fam.pairs x hx (enter _ hx kx px) (fun z hz => px z (Or.inl hz))
      y hy (enter _ hy ky py) (fun z hz => py z (Or.inl hz))

theorem construct (lo : 10 ≤ v) (short : ShortChains (V.sets r:Set G) m)
    (room : budget t m v ≤ u) (us : u ≤ s) (len : (4:ℝ)^t*s ≤ r)
    (guard : Guard V H t u) (pre : Preserved V v s H) :
    ∃ B : ℕ → Set G, Family V H v r B := by
  have vn : 0 ≤ v := by linarith only [lo]
  have un := (enough lo).trans room
  have sn : 0 ≤ s := by linarith only [un,us]
  induction t generalizing u H with
  | zero =>
    rw [pow_zero,one_mul] at len
    refine ⟨fun _ => {1},?_⟩
    constructor
    · exact fun _ _ => ⟨rfl,fun z hz => (show z = 1 from hz).symm ▸
        (show (1:G) ∈ H ∧ (1:G) ∈ V.sets r from ⟨H.one_mem,V.one (sn.trans len)⟩),
        fun z hz => by simp [show z = 1 from hz]⟩
    · intro l _ g _ z hz
      simp [show z = 1 from hz]
    · intro x hx y _ z _
      simp [show x = 1 from hx]
    · exact fun x hx kx _ y _ ky _ => guard x ⟨kx,V.mono un hx⟩ y ky
  | succ t ih =>
    have cost := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (Nat.le_succ t)) sn).trans len
    obtain ⟨a,ha,au,st⟩ := stable H lo room us cost short
    have lower := enough (t := t) (m := m) lo
    have base := lower.trans ha
    have sub : budget t m v ≤ s := by linarith only [ha,au,us,vn]
    have q := advance pre st vn (by linarith only [base]) (au.trans us)
    obtain ⟨C,fam⟩ := ih le_rfl sub cost (guard_next ha vn) q lower
    exact ⟨_,assemble fam guard pre st base vn au us cost⟩

end Ladder

end BabaiDiameter.LogLog.Packing
