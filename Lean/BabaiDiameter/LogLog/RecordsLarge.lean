import BabaiDiameter.LogLog.RecordsCount
import BabaiDiameter.LogLog.RecordsSize

/-! A table with rich intersections cannot generate a subgroup in the
small factor class. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Vtlean.NonVN
open scoped Classical

namespace Records
variable {s : Scales} {f : Frame s} {m : ℕ} {σ : ℝ}
variable {A T : Finset f.Q} (d : Data s f m A T σ)
include d

theorem Data.table (pos : 0 < σ) : 0 < T.card ∧ σ ≤ log (T.card:ℝ) := by
  obtain ⟨V,_,lower,stay⟩ := d.rich {1}
    (Finset.singleton_subset_iff.mpr (one_ball _ _)) (by rw [Finset.card_singleton]; exact d.mp)
  have sub : V ⊆ T := fun u hu => by simpa using stay u hu 1 (Finset.mem_singleton_self _)
  have num := Finset.card_le_card sub
  have vp := pos_card (pos.trans_le lower)
  exact ⟨vp.trans_le num,lower.trans (log_le_log (Nat.cast_pos.mpr vp) (Nat.cast_le.mpr num))⟩

theorem Data.cost {S : Finset f.Q} (sub : S ⊆ ball A (4*(m:ℝ)+12)) :
    S ⊆ f.V.sets (s.short*s.W^3) := by
  have pos := zero_le_one.trans s.short_one
  have le : (4*(m:ℝ)+12)*s.short ≤ s.short*s.W^3 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left d.window pos
  exact sub.trans ((f.V.words pos (by positivity) d.short).trans (f.V.mono le))

end Records

set_option maxRecDepth 15000 in
theorem records_large {s : Scales} (large : 10^600 ≤ s.q) (f : Frame s) {m : ℕ}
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
    (big : s.W^6 ≤ σ)
    (rad : let J := Subgroup.closure (T:Set f.Q)
      Small s.B J → ∃ R : Subgroup J, ∃ _ : R.Normal, Group.IsSolvable R ∧
        log (Nat.card (J ⧸ R)) ≤ s.ℓ^10*s.W^2)
    (freeze : ∀ S : Finset f.Q, S ⊆ f.V.sets (s.short*s.W^3) →
      Group.IsSolvable (Subgroup.closure (S:Set f.Q)) → (∃ x ∈ S, x ≠ 1) →
        ∃ z ∈ ball S (Real.sqrt (s.P:ℝ)), z ≠ 1 ∧ z ∈ f.V.sets ((s.P:ℝ)^6) ∧
          log ((S.image (fun g => g*z*g⁻¹)).card:ℝ) ≤ 10^530*s.W^3) :
    ¬ Small s.B (Subgroup.closure (T:Set f.Q)) := by
  have d : Records.Data s f m A T σ := ⟨large,mp,ml,chains,short,inside,nodis,rich⟩
  intro small
  obtain ⟨R,norm,sol,bound⟩ := rad small
  obtain ⟨q,S,eq,ss⟩ := Records.fibers (T:=T) rfl R
  obtain ⟨pos,low⟩ := d.table ((pow_pos s.Wp 6).trans_le big)
  have more := (bound.trans_lt (Records.quotient_lt s)).trans_le (big.trans low)
  have live := Records.collision eq pos more
  have sub := Records.short_fibers eq inside
  obtain ⟨z,hz,nz,sz,orb⟩ := freeze S (d.cost sub) ss live
  have mem : z ∈ Subgroup.closure (A:Set f.Q) :=
    Records.word_mem (sqrt_nonneg _) (fun g hg =>
      Records.word_mem (by positivity) (fun _ ha => Subgroup.subset_closure ha) (sub hg)) hz
  have count := records_size large f mp ml chains A T short inside nodis rich z mem nz sz
    (fun g => g*z*g⁻¹) (Records.orbit_test z)
  have pair := (Records.orbit_log eq pos z).trans (add_le_add bound orb)
  exact d.fit.not_ge (big.trans (count.trans (mul_le_mul_of_nonneg_left pair (Nat.cast_nonneg _))))

end BabaiDiameter.LogLog
