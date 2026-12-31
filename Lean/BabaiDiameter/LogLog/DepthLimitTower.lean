import BabaiDiameter.LogLog.DepthMeter

/-! Iterating a centralizer test squares the dimension and divides the
guaranteed cost by four. The geometric radii allow one more commutator
with a short generator at each step. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Subgroup Real Vtlean.NonVN Layers
open scoped commutatorElement
variable {G : Type} [Group G] {F : Finset G} {P : ℝ}

private theorem short_witness {H L : Subgroup G} [H.Normal]
    (ctl : Controlled (wordBalls F) (P^10) L) (x : G)
    (fails : ¬∀ y ∈ L, ⁅x,y⁆ ∈ H) :
    ∃ z ∈ L, z ∈ ball F (P^10) ∧ ⁅x,z⁆ ∉ H := by
  obtain ⟨S,rfl,short⟩ := ctl
  let q := QuotientGroup.mk' H
  let C := (centralizer {q x}).comap q
  have criterion (z : G) : z ∈ C ↔ ⁅x,z⁆ ∈ H := by
    rw [mem_comap,mem_centralizer_singleton_iff,← QuotientGroup.eq_one_iff,
      ← QuotientGroup.mk'_apply,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact ⟨fun h => h.symm.eq,fun h => h.symm⟩
  by_contra! h
  have le : closure S ≤ C := (closure_le _).mpr fun z hz =>
    (criterion z).mpr (h z (subset_closure hz) (short hz))
  exact fails fun z hz => (criterion z).mp (le hz)

theorem test_radius {i : ℕ} (large : 10^10 ≤ P) (small : (4:ℝ)^i ≤ P) :
    4*P^16 ≤ P^20 / 4^i := by
  have four : 4 ≤ P := by linarith only [large]
  have one : 1 ≤ P := by linarith only [large]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ P * P^16 * P := by gcongr
    _ = P^18 := by ring
    _ ≤ P^20 := pow_le_pow_right₀ one (by decide)

private theorem step_radius {i : ℕ} (large : 10^10 ≤ P)
    (small : (4:ℝ)^(i+1) ≤ P) :
    2*(P^20 / 4^(i+1)) + 2*P^10 ≤ P^20 / 4^i := by
  have one : 1 ≤ P := by linarith only [large]
  have short : P^10 ≤ P^20 / 4^(i+1) := by
    apply le_trans _ (test_radius large small)
    linarith only [pow_le_pow_right₀ one (show 10 ≤ 16 by decide),
      show 0 ≤ P^16 by positivity]
  calc
    _ ≤ 4*(P^20 / 4^(i+1)) := by linarith only [short]
    _ = _ := by rw [pow_succ]; ring

theorem test_meter (large : 10^10 ≤ P) (a : Meter G) (dim : (a.dim:ℝ) ≤ P)
    (move : ∀ g ∈ ball F (P^20), g ≠ 1 → 1/10 ≤ a.cost g)
    (square : ∀ a : Meter G, ∀ L : Subgroup G, L.Normal → ∃ b : Meter G,
      b.dim = a.dim^2 ∧ (∀ x, (∀ z ∈ L, a.cost ⁅x,z⁆ = 0) → b.cost x = 0) ∧
      ∀ x, ∀ z ∈ L, a.cost ⁅x,z⁆ ≤ 4*b.cost x)
    {i : ℕ} {C : Subgroup G} (t : Test F P i C) (small : (4:ℝ)^i ≤ P) :
    C.Normal ∧ ∃ b : Meter G, log (b.dim:ℝ) ≤ 2^i * log P ∧
      (∀ x ∈ C, b.cost x = 0) ∧
      ∀ x ∈ ball F (P^20 / 4^i), x ∉ C → 1/(10*4^i) ≤ b.cost x := by
  induction t with
  | start =>
    refine ⟨normal_bot,a,?_,?_,?_⟩
    · rw [pow_zero,one_mul]
      exact log_le_log (Nat.cast_pos.mpr (Fintype.card_pos (α := a.I))) dim
    · intro x hx
      rw [mem_bot.mp hx,Meter.cost,map_one,sub_self,zero_mul,Matrix.frobeniusNorm_zero]
      norm_num
    · simpa only [pow_zero,div_one,mem_bot,mul_one] using move
  | @further i H _ L normal ctl K nk eq ih =>
    obtain ⟨hn,b,bound,zero,detect⟩ := ih ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (Nat.le_succ i)).trans small)
    obtain ⟨c,dim',vanish,compare⟩ := square b L normal
    refine ⟨nk,c,?_,fun x hx => vanish x fun z hz => zero _ ((eq x).mp hx z hz),?_⟩
    · rw [dim',Nat.cast_pow,log_pow,pow_succ,Nat.cast_ofNat]
      linarith only [bound]
    · intro x hx outside
      obtain ⟨z,hz,short,nz⟩ := short_witness ctl x (mt (eq x).mpr outside)
      have letter : ⁅x,z⁆ ∈ ball F (P^20 / 4^i) :=
        ball_mono (step_radius large small) ((wordBalls F).commutator
          (by positivity) (by positivity) hx short)
      have val := (detect _ letter nz).trans (compare x z hz)
      rw [pow_succ,← mul_assoc,← div_div]
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr (by rwa [mul_comm (c.cost x)])

end BabaiDiameter.LogLog.Depth
