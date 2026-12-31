import BabaiDiameter.LogLog.PackingCodesLight

/-! On each high class, one target index represents every transported
value. Recording these indices costs at most one additional dimension term. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Real Finset
open scoped Classical
namespace Codes
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  {k d B M : ℝ} {V : BallSystem G} {p : Law I} {ρ : I → I → ℝ}
  {R : G → I → I → Prop}

omit [Fintype G] [Fintype I] in
theorem Parts.high (a : Parts p ρ k d M) (big : 10^30 ≤ k) (large : k^120 ≤ M)
    (symm : ∀ i j, ρ i j = ρ j i) (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l)
    (dist : ∀ g ∈ V.sets (2*M), ∀ i j a c, R g i j → R g a c → |ρ i a-ρ j c| ≤ 1/M^1000) :
    ∃ c : G → (a.H.image a.label) → I,
      ∀ g ∈ V.sets 2, ∀ h ∈ V.sets 2, c g = c h →
        ∀ i ∈ a.H, ∀ j l, R g i j → R h i l → ρ j l ≤ 4/k^30 := by
  have mp := Transport.mp big large
  have kp : 0 < k := by linarith only [big]
  have sub := V.mono (by linarith only [mp] : 2 ≤ 2*M)
  have select (g : G) (b : a.H.image a.label) :
      ∃ z : I, ∀ i ∈ a.H, a.label i = b.val → ∀ j, R g i j →
        ∃ y ∈ a.H, a.label y = b.val ∧ R g y z := by
    by_cases ex : ∃ z, ∃ y ∈ a.H, a.label y = b.val ∧ R g y z
    · obtain ⟨z,ok⟩ := ex
      exact ⟨z,fun _ _ _ _ _ => ok⟩
    exact ⟨b.val,fun i hi e j hj => (ex ⟨j,i,hi,e,hj⟩).elim⟩
  choose c hit using select
  refine ⟨c,?_⟩
  have near (g : G) (hg : g ∈ V.sets 2) (i : I) (hi : i ∈ a.H)
      (j : I) (hj : R g i j) : ρ j (c g ⟨a.label i,mem_image_of_mem _ hi⟩) ≤ 2/k^30 := by
    obtain ⟨y,hy,eq,rel⟩ := hit g ⟨a.label i,mem_image_of_mem _ hi⟩ i hi rfl j hj
    have low := (abs_le.mp (dist g (sub hg) _ _ _ _ hj rel)).1
    have le : 1/M^1000 ≤ 1/k^30 := one_div_le_one_div_of_le (pow_pos kp _)
      ((pow_le_pow_right₀ (by linarith only [big] : 1 ≤ k) (by decide : 30 ≤ 120)).trans
        (large.trans (le_self_pow₀ mp (by decide))))
    rw [show (2:ℝ)/k^30 = 1/k^30+1/k^30 by rw [← add_div]; norm_num]
    linarith only [low,a.close i hi y hy eq.symm,le]
  intro g hg h hh e i hi j l hj hl
  let b : a.H.image a.label := ⟨a.label i,mem_image_of_mem _ hi⟩
  have l₁ : ρ j (c g b) ≤ 2/k^30 := near g hg i hi j hj
  have l₂ : ρ l (c h b) ≤ 2/k^30 := near h hh i hi l hl
  rw [e] at l₁
  rw [symm] at l₂
  exact (tri _ _ _).trans ((add_le_add l₁ l₂).trans_eq (by rw [← add_div]; norm_num))

omit [Fintype G] in
theorem Parts.count_all (a : Parts p ρ k d M) (big : 10^30 ≤ k) (dp : 1 ≤ d)
    (size : (Fintype.card I:ℝ) ≤ d) (upper : log d ≤ k^2/10)
    (c : G → Equiv.Perm I) (card : log (((V.sets 2).image c).card:ℝ) ≤ 10^26*d)
    (t : G → (a.H.image a.label) → I) :
    log (((V.sets 2).image (fun g => (c g,t g))).card:ℝ) ≤ 10^28*d := by
  have _ : Nonempty I := ⟨p.support_nonempty.choose⟩
  have kp : 0 < k := by linarith only [big]
  have non : (V.sets 2).Nonempty := ⟨1,V.one (by norm_num)⟩
  have sub : (V.sets 2).image (fun g => (c g,t g)) ⊆ (V.sets 2).image c ×ˢ univ := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image_of_mem c hg,mem_univ _⟩
  have u : log (Fintype.card I) ≤ k^2/10 :=
    (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) size).trans upper
  have cost : ((a.H.image a.label).card:ℝ)*log (Fintype.card I) ≤ d := by
    apply le_trans (mul_le_mul a.count u
      (log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) (by positivity))
    rw [show 4*d/k^4 * (k^2/10) = (4/10)*d/k^2 by field_simp]
    exact (div_le_self (by positivity) (one_le_pow₀ (by linarith : 1 ≤ k))).trans
      (by linarith only [dp])
  apply (log_le_log (Nat.cast_pos.mpr (non.image _).card_pos)
    (Nat.cast_le.mpr (card_le_card sub))).trans
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_mul,Nat.cast_pow,
    log_mul (Nat.cast_pos.mpr (non.image c).card_pos).ne' (by positivity),log_pow]
  linarith only [card,cost,dp]

end Codes
end BabaiDiameter.LogLog.Packing
