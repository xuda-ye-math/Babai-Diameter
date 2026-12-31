import BabaiDiameter.LogLog.PackingArrayNormalize

/-! For a fixed block, restrict first to the elements on which every test is good. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

variable {G I J A B : Type} [Group G] [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype A] [Fintype B] {V : BallSystem G} {U : G →* Matrix I I ℂ}
    {Y : Finset G} {x : A → G} {z : B → G} {f : G → A → B → G}
    {k d T δ r : ℝ}
variable [Fintype G]

namespace Bundle
variable (h : Bundle V (entries Y f) k d T δ U J)

theorem code (table : Table V T r Y x z f) (ac : (Fintype.card A:ℝ) ≤ k)
    (bc : (Fintype.card B:ℝ) ≤ k) (j : J) :
    Encoded (fun y => y ∈ Y ∧ h.good x z j y) (10^10*(h.Q j).rank)
      (fun y t => ∀ q : A × B, ‖h.ζ j (f y q.1 q.2)-h.ζ j (f t q.1 q.2)‖ ≤ δ/100) := by
  let L := Y.filter (h.good x z j)
  have sub : L ⊆ Y := filter_subset _ _
  have ok (y : G) (hy : y ∈ L) := (mem_filter.mp hy).2
  by_cases ne : L.Nonempty
  · obtain ⟨a,ha⟩ := show ∃ a, a ∈ L from ne
    have da := ok a ha
    have central : ∀ y ∈ L, ∀ i l, (∀ s, Commute (f y i l) (x s)) ∧
        (∀ b, Commute (f y i l) (z b)) ∧ ∀ g ∈ L, Commute (f y i l) g := by
      intro y hy i l
      obtain ⟨c,u,v⟩ := table.central y (sub hy) i l
      exact ⟨c,u,fun g hg => v g (sub hg)⟩
    have comm (u : G) (hu : u ∈ L ∨ u ∈ Set.range x ∨ u ∈ Set.range z) :
        (U u*h.normalized j-h.normalized j*U u).frobeniusNorm ≤ 1/k^100 :=
      hu.elim (fun m => (ok _ m).move _ (.inl rfl)) (fun hm => da.move _ (.inr hm))
    obtain ⟨C,ft,c,bound,near⟩ := phases U h.uni h.big ac bc L ne x z f table.shape central
      (h.normalized j) (h.Q j) (h.normalized_psd j) (h.normalized_unit j da.1) (h.proj j)
      da.rank da.leak comm (h.ζ j) (h.phase j) (fun y hy => (ok y hy).phase)
    refine Encoded.of_image ne c (fun _ hy => mem_filter.mpr hy) bound ?_
    exact fun y hy t ht e q => (near y hy t ht e q.1 q.2).trans (phase_small h.big h.gap)
  · exact Encoded.trivial (by positivity) (fun y hy => ne ⟨y,mem_filter.mpr hy⟩)

include h in
theorem count (table : Table V T r Y x z f) (ne : Y.Nonempty) (ac : (Fintype.card A:ℝ) ≤ k)
    (bc : (Fintype.card B:ℝ) ≤ k) : log ((Y.image f).card:ℝ) ≤ 10^20*d := by
  have le := h.pack ne f (fun y (q : A × B) => f y q.1 q.2)
    (fun y hy q => entry hy _ _) (fun _ _ e => funext fun i => funext fun l => e (i,l))
    (h.good x z) (h.missed table ac bc) (by norm_num : (0:ℝ) ≤ 10^10)
    (h.code table ac bc)
  linarith only [le,h.dp]

end Bundle

end BabaiDiameter.LogLog.Packing.Spectral
