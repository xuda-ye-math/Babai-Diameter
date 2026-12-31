import BabaiDiameter.LogLog.OrbitTestsAll

/-! The short list of conjugators for a frame and one short seed. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Vtlean.NonVN

theorem orbit {s : Scales} (_large : 10 ^ 400 ≤ s.q) {m : ℕ} (mp : 1 ≤ m)
    (small : (m : ℝ) ≤ s.W ^ 2) (chains : s.Chains m) (f : Frame s) (S : Finset f.Q)
    (x : f.Q) (letters : S ⊆ f.V.sets ((s.P : ℝ) ^ 60)) (seed : x ∈ f.V.sets ((s.P : ℝ) ^ 60)) :
    ∃ F : Finset f.Q, F ⊆ ball S (m : ℝ) ∧ F.card < m ∧
      ∀ y ∈ f.V.sets ((s.P : ℝ) ^ 60), (∀ g ∈ F, Commute y (g * x * g⁻¹)) →
        ∀ g ∈ Subgroup.closure (S : Set f.Q), Commute y (g * x * g⁻¹) := by
  classical
  let C := (f.V.sets ((s.P : ℝ) ^ 100) : Set f.Q)
  have msmall := small.trans (pow_le_pow_left₀ s.Wp.le s.W_le_P 2)
  have short : ShortChains
      (C ∪ {z | ∃ a ∈ ({x} : Set f.Q), ∃ g ∈ ball S (m : ℝ), g * a * g⁻¹ = z}) m := by
    rw [Set.union_eq_self_of_subset_right]
    · exact chains.2 f
    rintro _ ⟨a, ha, g, hg, rfl⟩
    rw [Set.mem_singleton_iff.mp ha]
    exact OrbitTests.frame_length letters seed msmall hg
  have yp : 1 ≤ s.a.Y := Nat.cast_pos.mp s.Yp
  obtain ⟨T, card, mem, test⟩ := orbit_all S {x} C m s.a.Y mp yp short
    (f.volume.trans_lt s.a.X_lt)
  have choose_rep (t : T) : ∃ g ∈ ball S (m : ℝ), g * x * g⁻¹ = t.val := by
    obtain ⟨a, ha, g, hg, eq⟩ := mem _ t.property
    rw [Set.mem_singleton_iff.mp ha] at eq
    exact ⟨g, hg, eq⟩
  choose rep inside image using choose_rep
  refine ⟨T.attach.image rep, ?_, Finset.card_image_le.trans_lt
    (Finset.card_attach.trans_lt card), ?_⟩
  · intro g hg
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hg
    exact inside t
  intro y hy pass
  have reach : ∀ g ∈ ball S (s.a.Y : ℝ), g * y * g⁻¹ ∈ C :=
    fun _ hg => OrbitTests.frame_length letters hy
      (s.Y_bound.trans (le_self_pow₀ s.P1 (by decide))) hg
  apply test y reach _ x rfl
  intro t ht
  have ok := pass _ (Finset.mem_image_of_mem rep (Finset.mem_attach T ⟨t, ht⟩))
  rw [image] at ok
  exact ok

end BabaiDiameter.LogLog
