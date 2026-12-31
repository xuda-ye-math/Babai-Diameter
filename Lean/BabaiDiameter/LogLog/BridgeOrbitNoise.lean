import BabaiDiameter.LogLog.BridgeCenter

/-! Translated samples indexed inside the large finite set. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] {d : ℕ}

namespace Orbit
variable (s : Orbit G d)

def slot (g : G) (h : ∀ k ∈ s.S, g*k ∈ s.D) : ↥s.S ↪ ↥s.D where
  toFun k := ⟨g*k.val,h _ k.property⟩
  inj' := by
    intro i j eq
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val eq))

def labels (g : G) (h : ∀ k ∈ s.S, g*k ∈ s.D) := Finset.univ.map (s.slot g h)

theorem labels_card (g : G) (h : ∀ k ∈ s.S, g*k ∈ s.D) :
    (s.labels g h).card = s.S.card := by simp [labels]

theorem labels_average (g : G) (h : ∀ k ∈ s.S, g*k ∈ s.D) :
    sampleMean s.points (s.labels g h) = s.U g s.p := by
  rw [sampleMean,s.labels_card,labels,Finset.sum_map,p,sampleMean,map_smul,map_sum]
  congr 1
  rw [← Finset.sum_coe_sort s.S]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact s.U_mul g k.val s.w

theorem noise_diff {g h : G} {u : ℝ}
    (ig : ∀ k ∈ s.S, g*k ∈ s.D) (ih : ∀ k ∈ s.S, h*k ∈ s.D)
    (b : ∀ k ∈ s.S, ∀ l ∈ s.S, ‖s.U (g*k) s.w-s.U (h*l) s.w‖ ≤ u) (z : E d) :
    |⟪z,s.U g s.p-s.U h s.p⟫| ≤ 2*√(s.ZNoise z)*u := by
  rw [← s.labels_average g ig,← s.labels_average h ih]
  refine W_average s.points s.hn (s.labels_card g ig) (s.labels_card h ih) ?_ z
  intro i hi j hj
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hj
  exact b _ k.property _ l.property

theorem noise_first (into : s.Cover) {g : G} (hg : g ∈ s.A (s.L+3*s.T)) (z : E d) :
    |⟪z,s.b g⟫| ≤ 2*√(s.ZNoise z)*(‖s.b g‖+4*s.ρ) := by
  have i := s.into_S into (s.one_mem (by linarith only [s.Lp,s.Tp]))
  have h := s.noise_diff (u:=‖s.b g‖+4*s.ρ) (s.into_S into hg) i
    (fun k hk l hl => by rw [one_mul]; exact s.first_distance g hk hl) z
  rw [s.U_one] at h
  exact h

theorem noise_second (into : s.Cover) {g : G} (hg : g ∈ s.A s.T) {h : G} (hh : h ∈ s.S)
    (z : E d) : |⟪z,s.U g (s.b h)⟫| ≤ 6*s.ρ*√(s.ZNoise z) := by
  have he := s.mono (show s.T ≤ s.L+3*s.T by linarith only [s.Lp,s.Tp]) hg
  have a := s.noise_diff (u:=3*s.ρ) (into g he h hh) (s.into_S into he)
    (fun k hk l hl => s.second_distance g hh hk hl) z
  rw [b,map_sub,← s.U_mul]
  exact a.trans_eq (by ring)

end Orbit

end BabaiDiameter.LogLog.Bridge
