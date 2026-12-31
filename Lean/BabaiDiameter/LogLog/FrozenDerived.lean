import BabaiDiameter.LogLog.FrozenSparse

/-! The derived-word bound inside a marked subgroup, measured in the
ambient ball system. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real

variable {L : Type} [Group L] [Finite L] {Z r j : ℕ}

theorem derived_cost (large : 10^10 ≤ Z) (depth : (4:ℝ)^j ≤ (Z:ℝ)^10)
    (room : Z^15 < r) : (4:ℝ)^j * (1 + Layers.overhead 1 (2*(Z:ℝ))) ≤ r := by
  have e : ⌈2 * (2 * (Z:ℝ))⌉₊ = 4*Z := by
    rw [show 2 * (2 * (Z:ℝ)) = (↑(4*Z:ℕ):ℝ) by push_cast; ring,Nat.ceil_natCast]
  have low : (10:ℝ) ≤ Z := by exact_mod_cast (show 10 ≤ Z by omega)
  have one : (1:ℝ) ≤ Z := by linarith only [low]
  have overhead : 1 + Layers.overhead 1 (2*(Z:ℝ)) ≤ (Z:ℝ)^2 := by
    unfold Layers.overhead
    rw [e,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [low]
  apply (mul_le_mul depth overhead (add_nonneg zero_le_one
    (Layers.overhead_nn zero_le_one)) (by positivity)).trans
  rw [← pow_add]
  exact (pow_le_pow_right₀ one (by decide : 10+2 ≤ 15)).trans
    (by exact_mod_cast room.le)

theorem derived_control (large : 10^10 ≤ Z) (size : log (Nat.card L) ≤ 2*(Z:ℝ))
    (depth : (4:ℝ)^j ≤ (Z:ℝ)^10) (room : Z^15 < r)
    {S : Finset L} {T : Set L} (sub : T ⊆ (S : Set L)) :
    Layers.Controlled (wordBalls S) r (Layers.term (Subgroup.closure T) j) := by
  classical
  let W := Subgroup.closure T
  let _ := Fintype.ofFinite W
  let B := (wordBalls S).restrict W
  obtain ⟨A,gen,mem⟩ := internal_generators T
  have short : A ⊆ B.sets 1 := by
    intro x hx
    exact (BallSystem.mem_restrict (wordBalls S)).mpr (subset_ball le_rfl (sub (mem x hx)))
  have data : Layers.Generating B A 1 (2*(Z:ℝ)) :=
    ⟨subgroup_size size W,zero_le_one,short,gen⟩
  have init : Layers.Controlled B 1 ⊤ := ⟨A,gen,Finset.coe_subset.mpr short⟩
  obtain ⟨R,eq,cost⟩ := data.bound zero_le_one init le_rfl (derived_cost large depth room)
  refine ⟨W.subtype '' R,?_,?_⟩
  · rw [← MonoidHom.map_closure,eq,Layers.map,Subgroup.map_top,Subgroup.range_subtype]
  · rintro _ ⟨x,hx,rfl⟩
    exact (BallSystem.mem_restrict (wordBalls S)).mp (cost hx)

variable {F I : Type} [Group F] [Finite F] [Fintype I]
    {S : Finset (F × Equiv.Perm I)} {P : Finset I}

theorem paired_term (large : 10^10 ≤ Z)
    (size : log (Nat.card (F × Equiv.Perm I)) ≤ 2*(Z:ℝ))
    (depth : (4:ℝ)^j ≤ (Z:ℝ)^10) (room : Z^15 < r) :
    Layers.term ((Subgroup.closure (mark S P)).map (MonoidHom.fst F (Equiv.Perm I))) j ≤
      (paired S j P r).map (MonoidHom.fst F (Equiv.Perm I)) := by
  let H := Subgroup.closure (mark S P)
  let q := MonoidHom.fst F (Equiv.Perm I)
  have first : (Layers.term H j).map q ≤ Subgroup.derivedSeries F j := by
    rw [Layers.map,← Layers.top]
    exact Layers.mono le_top j
  rw [← Layers.map]
  apply Subgroup.map_mono
  obtain ⟨R,eq,short⟩ := derived_control large size depth room
    (show mark S P ⊆ (S : Set (F × Equiv.Perm I)) from fun _ hx => hx.1)
  rw [← eq]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  have mem : x ∈ Layers.term H j := eq ▸ Subgroup.subset_closure hx
  have fd : q x ∈ Subgroup.derivedSeries F j := first ⟨x,mem,rfl⟩
  exact Subgroup.subset_closure (show x ∈ letters S j P r from
    ⟨short hx,fd,marked_fix (Layers.le H j mem)⟩)

end BabaiDiameter.LogLog.Frozen
