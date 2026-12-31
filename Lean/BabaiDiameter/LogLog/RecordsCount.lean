import BabaiDiameter.LogLog.RecordsCosets

/-! A conjugate over a fixed coset is a conjugate by a relative
difference followed by the chosen representative of that coset. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Records
open Real Vtlean.NonVN
open scoped Classical

variable {G Y : Type} [Group G] {A T V D S : Finset G} {s : Scales} {f : Frame s}
  {m : ℕ} {σ : ℝ}

theorem orbit_card [Finite Y] {q : G → Y} (eq : (S:Set G) = Frozen.diff T q) (z : G) :
    (T.image (fun g => g*z*g⁻¹)).card ≤
      Nat.card Y * (S.image (fun g => g*z*g⁻¹)).card := by
  have pick (y : Y) : ∃ u : G, (∃ v ∈ T, q v = y) → u ∈ T ∧ q u = y := by
    by_cases h : ∃ v ∈ T, q v = y
    · obtain ⟨v,hv,e⟩ := h
      exact ⟨v,fun _ => ⟨hv,e⟩⟩
    · exact ⟨1,fun hv => (h hv).elim⟩
  choose rep good using pick
  let U := S.image (fun g => g*z*g⁻¹)
  let output (a : Y × U) := rep a.1 * a.2.val * (rep a.1)⁻¹
  let _ := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card]
  have size : (Finset.univ : Finset (Y × U)).card = Fintype.card Y * U.card := by
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_coe]
  apply le_trans _ size.le
  apply Finset.card_le_card_of_surjOn output
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hu,e⟩ := good (q v) ⟨v,hv,rfl⟩
  let u := rep (q v)
  have mem : u⁻¹*v ∈ S := by
    change u⁻¹*v ∈ (S:Set G)
    rw [eq]
    exact ⟨u,hu,v,hv,e,rfl⟩
  refine ⟨(q v,⟨_,Finset.mem_image_of_mem (fun g => g*z*g⁻¹) mem⟩),Finset.mem_univ _,?_⟩
  change u*((u⁻¹*v)*z*(u⁻¹*v)⁻¹)*u⁻¹ = v*z*v⁻¹
  simp [mul_inv_rev,mul_assoc]

theorem orbit_log [Finite Y] {q : G → Y} (eq : (S:Set G) = Frozen.diff T q)
    (pos : 0 < T.card) (z : G) :
    log ((T.image (fun g => g*z*g⁻¹)).card:ℝ) ≤
      log (Nat.card Y) + log ((S.image (fun g => g*z*g⁻¹)).card:ℝ) := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp pos
  have card := orbit_card eq z
  have lp : 0 < (T.image (fun g => g*z*g⁻¹)).card := Finset.card_pos.mpr
    ⟨_,Finset.mem_image_of_mem _ hu⟩
  have rp := Nat.pos_of_mul_pos_right (lp.trans_le card)
  have le := log_le_log (Nat.cast_pos.mpr lp) (Nat.cast_le.mpr card)
  rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr rp).ne'
    (Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left (lp.trans_le card))).ne'] at le
  exact le

theorem orbit_test (z : G) (u : G) (_hu : u ∈ T) (v : G) (_hv : v ∈ T)
    (eq : u*z*u⁻¹ = v*z*v⁻¹) : Commute (u⁻¹*v) z := by
  have h := congrArg (fun x => u⁻¹*x*v) eq.symm
  change (u⁻¹*v)*z = z*(u⁻¹*v)
  simpa [mul_assoc] using h

end BabaiDiameter.LogLog.Records
