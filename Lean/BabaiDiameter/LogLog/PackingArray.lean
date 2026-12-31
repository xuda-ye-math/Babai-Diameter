import BabaiDiameter.LogLog.PackingArrayCombine
import BabaiDiameter.LogLog.PackingArrayScalar

/-! Counting commuting elements and arrays of central commutators. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Packing
open Real Matrix
open scoped Classical commutatorElement ComplexOrder MatrixOrder
theorem single {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (V : BallSystem G) (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (ρ : Matrix I I ℂ) (st : Quantum.State ρ) {k d T δ : ℝ}
    (big : 10^30 ≤ k) (dp : 1 ≤ d) (size : Real.log (4*d) ≤ k^2/10)
    (room : k^1000000 ≤ T) (rank : (ρ.rank:ℝ) ≤ 2*d)
    (move : ∀ x ∈ V.sets T, (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/T)
    (gap : 1/k^2 ≤ δ) (small : δ ≤ 1)
    (sep : ∀ x ∈ V.sets T, x ≠ 1 → δ/3 ≤ ((U x-1)*CFC.sqrt ρ).frobeniusNorm)
    (Y : Finset G) (ne : Y.Nonempty) (sub : Y ⊆ V.sets 2)
    (comm : ∀ a ∈ Y, ∀ b ∈ Y, Commute a b) :
    Real.log (Y.card:ℝ) ≤ 10^20*d*(1+Real.log (1/δ)) := by
  have data : Spectral.Data V U ρ k d T δ :=
    ⟨uni,st,big,dp,size,room,rank,move,gap,small,sep⟩
  have short := sub.trans (V.mono (show 2 ≤ T by linarith only [data.large]))
  have diff (a : G) (ha : a ∈ Y) (b : G) (hb : b ∈ Y) : a⁻¹*b ∈ V.sets T :=
    V.mono (by linarith only [data.large] : (2:ℝ)+2 ≤ T)
      (V.diff (by norm_num) (by norm_num) (sub ha) (sub hb))
  obtain ⟨_,_,_,⟨bundle⟩⟩ := data.bundle Y comm short diff
  exact bundle.single ne

variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (V : BallSystem G) (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (ρ : Matrix I I ℂ) (st : Quantum.State ρ) {k d T δ r : ℝ}
    (big : 10^30 ≤ k) (dp : 1 ≤ d) (size : Real.log (4*d) ≤ k^2/10)
    (room : k^1000000 ≤ T) (rank : (ρ.rank:ℝ) ≤ 2*d)
    (move : ∀ x ∈ V.sets T, (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/T)
    (gap : 1/k^2 ≤ δ) (small : δ ≤ 1)
    (sep : ∀ x ∈ V.sets T, x ≠ 1 → δ/3 ≤ ((U x-1)*CFC.sqrt ρ).frobeniusNorm)
include uni st big dp size room rank move gap small sep

theorem arrays (rp : 2 ≤ r) (fit : 20*r ≤ T) {A B : Type} [Fintype A] [Fintype B]
    (ac : (Fintype.card A:ℝ) ≤ k) (bc : (Fintype.card B:ℝ) ≤ k)
    (Y : Finset G) (ne : Y.Nonempty) (sub : Y ⊆ V.sets 2)
    (x : A → G) (z : B → G) (f : G → A → B → G)
    (xm : ∀ i, x i ∈ V.sets r) (zm : ∀ j, z j ∈ V.sets r)
    (shape : (∀ y i j, f y i j = ⁅y,z j⁆) ∨ (∀ y i j, f y i j = ⁅y*x i*y⁻¹,z j⁆))
    (central : ∀ y ∈ Y, ∀ i j, (∀ a, Commute (f y i j) (x a)) ∧
      (∀ b, Commute (f y i j) (z b)) ∧ ∀ g ∈ Y, Commute (f y i j) g) :
    Real.log ((Y.image f).card:ℝ) ≤ 10^20*d := by
  have data : Spectral.Data V U ρ k d T δ :=
    ⟨uni,st,big,dp,size,room,rank,move,gap,small,sep⟩
  have table : Spectral.Table V T r Y x z f :=
    ⟨rp,fit,sub,xm,zm,shape,central⟩
  obtain ⟨_,_,_,⟨bundle⟩⟩ := data.bundle _ table.comm table.subT table.diff
  exact bundle.count table ne ac bc

end BabaiDiameter.LogLog.Packing
