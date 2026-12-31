import BabaiDiameter.LogLog.RecordsDetect

/-! A record on the intersection table yields an injective tuple of
records on a large subset of the sixfold word ball. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Vtlean.NonVN
open scoped Classical

namespace Records

theorem inject {G Y : Type} [Group G] [DecidableEq Y] {A T V D : Finset G} {z : G}
    (detect : ∀ x ∈ ball A 12, (∀ g ∈ D, Commute (g*x*g⁻¹) z) → x = 1)
    (small : V ⊆ ball A 6) (stay : ∀ u ∈ V, ∀ g ∈ D, g*u*g⁻¹ ∈ T)
    (r : G → Y) (test : ∀ u ∈ T, ∀ v ∈ T, r u = r v → Commute (u⁻¹*v) z) :
    V.card ≤ (T.image r).card^D.card := by
  let code (x : V) (g : D) : T.image r :=
    ⟨r (g.val*x.val*g.val⁻¹),Finset.mem_image_of_mem r (stay _ x.property _ g.property)⟩
  have inj : Function.Injective code := by
    intro u v same
    have cost : u.val⁻¹*v.val ∈ ball A 12 := ball_mono (by norm_num : (6:ℝ)+6 ≤ 12)
      (mem_ball_mul (by norm_num) (by norm_num) (mem_ball_inv (small u.property)) (small v.property))
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    apply detect _ cost
    intro g hg
    have h := test _ (stay _ u.property g hg) _ (stay _ v.property g hg)
      (congrArg Subtype.val (congrFun same ⟨g,hg⟩))
    change Commute ((MulAut.conj g) (u.val⁻¹*v.val)) z
    rw [map_mul,map_inv]
    exact h
  have size := Fintype.card_le_of_injective code inj
  rwa [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at size

end Records

theorem records_size {s : Scales} (large : 10^600 ≤ s.q) (f : Frame s) {m : ℕ}
    (mp : 1 ≤ m) (ml : (m:ℝ) ≤ 10^501*s.W) (chains : s.Chains m)
    (A T : Finset f.Q) (short : A ⊆ f.V.sets s.short)
    (inside : T ⊆ ball A (2*(m:ℝ)+6))
    (nodis : ∀ x ∈ ball A (4*(m:ℝ)+12), x ≠ 1 →
      ∀ y ∈ Subgroup.closure (A:Set f.Q), y ≠ 1 → y ∈ f.V.sets ((s.P:ℝ)^6) →
        ¬∀ g ∈ Subgroup.closure (A:Set f.Q), Commute (g*x*g⁻¹) y)
    {σ : ℝ}
    (rich : ∀ D : Finset f.Q, D ⊆ ball A (m:ℝ) → D.card ≤ m →
      ∃ V : Finset f.Q, V ⊆ ball A 6 ∧ σ ≤ log (V.card:ℝ) ∧
        ∀ u ∈ V, ∀ g ∈ D, g*u*g⁻¹ ∈ T)
    (z : f.Q) (mem : z ∈ Subgroup.closure (A:Set f.Q)) (nz : z ≠ 1)
    (sz : z ∈ f.V.sets ((s.P:ℝ)^6)) {Y : Type} [DecidableEq Y] (r : f.Q → Y)
    (test : ∀ u ∈ T, ∀ v ∈ T, r u = r v → Commute (u⁻¹*v) z) :
    σ ≤ (m:ℝ)*log ((T.image r).card:ℝ) := by
  have d : Records.Data s f m A T σ := ⟨large,mp,ml,chains,short,inside,nodis,rich⟩
  obtain ⟨D,sub,num,detect⟩ := d.detect z mem nz sz
  obtain ⟨V,small,lower,stay⟩ := rich D sub num
  have nonneg := Records.log_nat (T.image r).card
  by_cases pos : 0 < σ
  · have card := Records.inject detect small stay r test
    have le := log_le_log (Nat.cast_pos.mpr (Records.pos_card (pos.trans_le lower)))
      (Nat.cast_le.mpr card)
    rw [Nat.cast_pow,log_pow] at le
    exact (lower.trans le).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr num) nonneg)
  · exact (not_lt.mp pos).trans (mul_nonneg (Nat.cast_nonneg _) nonneg)

end BabaiDiameter.LogLog
