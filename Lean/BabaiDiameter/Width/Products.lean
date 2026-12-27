import BabaiDiameter.Width.Perfect

/-! Surjectivity of short products of commutators without a sharp width theorem. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P : Type*} [Group G] [Group H] [Group P] {μ ν : Law G} {s r t X Y : ℝ}

variable [Finite G] [Group.IsPerfect G] {V : BallSystem H} {p : H →* P} {e : G →* P}
  {D : Subgroup H}

theorem commutators (sn : 0 ≤ s) (size : log (Nat.card G) ≤ X)
    (a : ∀ x y : G, ∃ z ∈ V.sets s, z ∈ D ∧ p z = e ⁅x,y⁆) :
    ∀ x, ∃ z ∈ V.sets (((⌈2*X⌉₊:ℝ)+1)*(4*s)), z ∈ D ∧ p z = e x := by
  let : Fintype G := Fintype.ofFinite _
  have h := (mix_uniform (G:=G) (by norm_num : (0:ℝ) ≤ 1/8)).refresh
  have m : Through V p e D s (bracket (unif G) (unif G)) := by
    intro z hz
    obtain ⟨x,_,hm⟩ := Law.mem_support_bind.mp hz
    obtain ⟨y,_,rfl⟩ := Law.mem_support_map.mp hm
    exact a x y
  have b := m.product m sn sn
  have c : Through V p e D (4*s) (four (bracket (unif G) (unif G))) :=
    (b.product b (by positivity) (by positivity)).mono (by linarith)
  have full := (h.run _).full (duration size)
  have short := c.run (by positivity) (⌈2*X⌉₊+1)
  rw [Nat.cast_add,Nat.cast_one] at short
  exact fun x => short x (full x)

theorem bounded (e : G →* H) (sn : 0 ≤ s) (size : log (Nat.card G) ≤ X)
    (a : ∀ x y : G, e ⁅x,y⁆ ∈ V.sets s) (x : G) :
    e x ∈ V.sets (((⌈2*X⌉₊:ℝ)+1)*(4*s)) := by
  obtain ⟨z,hz,_,k⟩ := commutators (p:=MonoidHom.id H) (e:=e) (D:=⊤) (V:=V)
    sn size (fun a' b' => ⟨_,a a' b',Subgroup.mem_top _,rfl⟩) x
  exact (show z = e x from k) ▸ hz

omit [Finite G] [Group.IsPerfect G] in
theorem replace {q : H →* P} (c : q.ker ≤ Subgroup.center H) {x y a b : H}
    (hx : q a = q x) (hy : q b = q y) : ⁅x,y⁆ = ⁅a,b⁆ := by
  have k : a⁻¹*x ∈ Subgroup.center H := c (MonoidHom.mem_ker.mpr (by
    rw [map_mul,map_inv,hx,inv_mul_cancel]))
  have l : b⁻¹*y ∈ Subgroup.center H := c (MonoidHom.mem_ker.mpr (by
    rw [map_mul,map_inv,hy,inv_mul_cancel]))
  have h : ⁅a⁻¹*x,y⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp k y).symm
  have h' : ⁅a,b⁻¹*y⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp l a)
  calc
    _ = ⁅a*(a⁻¹*x),y⁆ := by rw [mul_inv_cancel_left]
    _ = ⁅a,y⁆ := by rw [commutatorElement_mul_left_eq_conj_mul,h,mul_one,mul_inv_cancel,one_mul]
    _ = ⁅a,b*(b⁻¹*y)⁆ := by rw [mul_inv_cancel_left]
    _ = _ := by rw [commutatorElement_mul_right_eq_mul_conj,h',mul_one,mul_inv_cancel_right]

end BabaiDiameter.Width
