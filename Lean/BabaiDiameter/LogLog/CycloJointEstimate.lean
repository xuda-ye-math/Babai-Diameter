import BabaiDiameter.LogLog.CycloComponents

/-! The scalar estimate for evaluation of the joint projection. -/
set_option autoImplicit false

open Polynomial

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Module.End

variable {E G : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  {U : G →* Module.End ℂ E} {μ : G → ℂ} {h : ℕ}
  {D Z n : ℕ} {S : Set G}
  {ν : G → ℂ} {m k : ℕ}
  {b : G} {x : E} {P : ℤ[X]} {c : ℕ}

theorem in_window (d2 : 2 ≤ D) (small : D^1000 ≤ Z) :
    D^10 ≤ Z^5 := by
  have one : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have le := (pow_le_pow_right₀ one (by decide : 10 ≤ 1000)).trans (cast_power small)
  exact (show D^10 ≤ Z by exact_mod_cast le).trans (Nat.le_self_pow (by decide) _)

theorem Covers.estimate_raw [FiniteDimensional ℂ E] (covers : Covers U S D n h)
    (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z) (d : Data U S D μ n h)
    (comm : ∀ g k, Commute (U g) (U k)) (freq : Frequencies D Z S U)
    (sel : Selection D n h c P) {w : List G} (letters : ∀ s ∈ w, s ∈ S)
    (len : w.length ≤ D^10) (v : E →ₗ[ℂ] ℂ) (x : E) (δ : ℝ) (pos : 0 ≤ δ)
    (bound : ∀ i : ℕ, i ≤ Z^6 → ‖v (((U w.prod)^i) x)‖ ≤ δ) :
    ‖v ((aeval (U w.prod) P) x)‖ ≤
      (if h = 1 then (D:ℝ)^34 else ((Z:ℝ)^(4*(h-1)))⁻¹) * δ := by
  obtain ⟨A,size,orders,spec,_⟩ := freq w letters (len.trans (in_window d2 small))
  obtain ⟨u,dec,gen,peak,kill⟩ := covers.components comm sel spec x
  have raw := peak_estimate d2 (cast_power large) (cast_power small) pos
    d.hn d.dep.pos d.hd sel.hc sel.cle (U w.prod) v x A size orders (P.map (algebraMap ℤ ℂ))
    u dec gen (fun z hz e => ⟨peak z hz e,sel.peak z e⟩)
    (fun z hz e => by rw [aeval_map_algebraMap]; exact kill z hz e)
    (fun i hi => bound i (by exact_mod_cast hi))
  rwa [aeval_map_algebraMap] at raw

theorem Covers.estimate [FiniteDimensional ℂ E] (covers : Covers U S D n h)
    (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z) (d : Data U S D μ n h)
    (comm : ∀ g k, Commute (U g) (U k)) (freq : Frequencies D Z S U)
    (sel : Selection D n h c P) {w : List G} (letters : ∀ s ∈ w, s ∈ S)
    (len : w.length ≤ D^10) (v : E →ₗ[ℂ] ℂ) (x : E) (δ : ℝ) (pos : 0 ≤ δ)
    (bound : ∀ i : ℕ, i ≤ Z^6 → ‖v (((U w.prod)^i) x)‖ ≤ δ) :
    ‖v ((aeval (U w.prod) P) x)‖ ≤ (D:ℝ)^34 * δ := by
  have raw := covers.estimate_raw d2 large small d comm freq sel letters len v x δ pos bound
  refine raw.trans (mul_le_mul_of_nonneg_right ?_ pos)
  split
  · exact le_rfl
  · have zp : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by omega)
    have dp : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ zp)).trans (one_le_pow₀ dp)

theorem Covers.one_estimate [FiniteDimensional ℂ E] (covers : Covers U S D n h)
    (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z) (d : Data U S D μ n h)
    (comm : ∀ g k, Commute (U g) (U k)) (freq : Frequencies D Z S U)
    (sel : Selection D n h c P) {w : List G} (letters : ∀ s ∈ w, s ∈ S)
    (len : w.length ≤ D^10) (v : E →ₗ[ℂ] ℂ) (x : E) (δ : ℝ) (pos : 0 ≤ δ)
    (bound : ∀ i : ℕ, i ≤ Z^6 → ‖v (((U w.prod)^i) x)‖ ≤ δ) (unit : h = 1 → P = 1) :
    ‖v ((aeval (U w.prod) P) x)‖ ≤ δ := by
  by_cases e : h = 1
  · rw [unit e,map_one]
    simpa using bound 0 (Nat.zero_le _)
  · have raw := covers.estimate_raw d2 large small d comm freq sel letters len v x δ pos bound
    rw [ite_eq_right e] at raw
    have zp : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by omega)
    exact raw.trans (mul_le_of_le_one_left pos (inv_le_one_of_one_le₀ (one_le_pow₀ zp)))

theorem select_exact (d2 : 2 ≤ D) (hn : 1 ≤ n) (le : n ≤ 2*D^2) (hh : 1 ≤ h)
    (hd : h ≤ D) : ∃ c P, Selection D n h c P ∧ (n = 1 → h = 1 → P = 1) := by
  by_cases e : n = 1 ∧ h = 1
  · obtain ⟨rfl,rfl⟩ := e
    refine ⟨1,1,⟨le_rfl,Nat.one_le_pow _ _ (by omega),by simp,?_,?_⟩,fun _ _ => rfl⟩
    · intro z _
      simp
    · intro z k lo _ ne cost
      have bound : 2*k ≤ 1 := (Nat.mul_le_mul_right _ (by omega : 2 ≤ orderOf z)).trans cost
      have : k = 0 := by omega
      simp [this]
  · obtain ⟨c,P,sel⟩ := select_polynomial d2 hn le hh hd
    exact ⟨c,P,sel,fun en eh => (e ⟨en,eh⟩).elim⟩

end BabaiDiameter.LogLog.Cyclo.Joint
