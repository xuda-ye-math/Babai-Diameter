import BabaiDiameter.LogLog.PackingArrayCode

/-! A commuting family uses a scalar phase net on each positive-rank block. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

open PhaseRows (RowLimit)
variable {G I J : Type} {Y : Finset G} {δ : ℝ}

def width (δ : ℝ) := ⌈1000*(1+log (1/δ))⌉₊

def rate (δ : ℝ) := 10000*(1+log (1/δ))

theorem rate_pos (dp : 0 < δ) (ds : δ ≤ 1) : 0 ≤ rate δ := by
  have l := log_nonneg ((le_div_iff₀ dp).mpr (by simpa using ds) : 1 ≤ 1/δ)
  unfold rate
  positivity

private theorem arc (dp : 0 < δ) (ds : δ ≤ 1) :
    let g := PhaseRows.gap (200/δ)
    0 < g ∧ 2*g ≤ δ/100 ∧ 1+g/2 ≤ 2^width δ*(g/2) ∧
    log ((↑(2^(width δ * 2):ℕ)):ℝ) ≤ rate δ := by
  intro g
  have l := log_nonneg ((le_div_iff₀ dp).mpr (by simpa using ds) : 1 ≤ 1/δ)
  have h : 1 ≤ 200/δ := (le_div_iff₀ dp).mpr (by linarith only [ds])
  let k := 200/δ
  have kp : 0 < k := zero_lt_one.trans_le h
  have gp : 0 < g := by unfold g PhaseRows.gap; positivity
  have b : 3*k^20 ≤ 2^width δ := by
    have le : 1000*(1+log (1/δ)) ≤ (width δ:ℝ) := Nat.le_ceil _
    have ll : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
    have lk : log k ≤ 10 + log (1/δ) := by
      have u := log_le_log (show (0:ℝ) < 200 by norm_num)
        (show (200:ℝ) ≤ 2^8 by norm_num)
      rw [log_pow,Nat.cast_ofNat] at u
      rw [show k = 200*(1/δ) by dsimp [k]; ring,log_mul (by norm_num) (by positivity)]
      linarith only [u,log_two_lt_d9]
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num)
      (by positivity),log_pow,log_pow,Nat.cast_ofNat]
    linarith only [le,l,lk,log_le_self (by norm_num : (0:ℝ) ≤ 3),
      mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α := ℝ) (width δ))]
  refine ⟨gp,?_,?_,?_⟩
  · have cap : g ≤ 1/k := one_div_le_one_div_of_le kp (le_self_pow₀ h (by decide))
    refine (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    unfold k
    field_simp
    ring
  · change 1+1/k^20/2 ≤ 2^width δ*(1/k^20/2)
    field_simp
    linarith only [b,one_le_pow₀ (n:=20) h]
  · have m : (width δ:ℝ) < 1000*(1+log (1/δ))+1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat,rate]
    linarith only [m,l,mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) (width δ))]

theorem scalar (ne : Y.Nonempty) (dp : 0 < δ) (ds : δ ≤ 1)
    (f : G → ℂ) (unit : ∀ x, ‖f x‖ = 1) :
    ∃ (C : Type) (_ : Fintype C) (c : G → C), log ((Y.image c).card:ℝ) ≤ rate δ ∧
      ∀ y ∈ Y, ∀ t ∈ Y, c y = c t → ‖f y-f t‖ ≤ δ/100 := by
  obtain ⟨gp,sm,fit,paid⟩ := arc dp ds
  let g := PhaseRows.gap (200/δ)
  have cap : RowLimit Y (fun y (_ : Unit) => f y) g (2^(width δ*2)) := by
    intro Z _ sep
    have h := bounded_packing Z f (by dsimp [g]; positivity : 0 < g/2) fit
      (fun y _ => (unit y).le) (by
        intro y hy t ht ne
        obtain ⟨_,u⟩ := sep y hy t ht ne
        rw [add_halves]
        exact u)
    rwa [Complex.finrank_real_complex] at h
  obtain ⟨C,ft,c,b,near⟩ := PhaseRows.encode (fun y (_ _ : Unit) => f y) ne gp univ
    (2^(width δ*2)) (fun _ _ => cap)
  simp only [card_univ,Fintype.card_unit,Nat.cast_one,one_mul] at b
  exact ⟨C,ft,c,b.trans paid,fun y hy t ht e => (near y hy t ht e () (mem_univ _) ()).trans sm⟩

variable [Group G] [Fintype I] [DecidableEq I] [Fintype J]
    {V : BallSystem G} {k d T : ℝ} {U : G →* Matrix I I ℂ}

theorem Bundle.single (h : Bundle V Y k d T δ U J) (ne : Y.Nonempty) :
    log (Y.card:ℝ) ≤ 10^20*d*(1+log (1/δ)) := by
  have dp := delta_pos h.big h.gap
  have rn := rate_pos dp h.small
  let good := fun j (_ : G) => 0 < (h.Q j).rank
  have lost : ∀ y ∈ Y, h.omitMass (fun j => good j y) ≤ loss k := by
    intro y _
    apply le_trans _ (h.leak.trans (err_le h.big))
    apply sum_le_sum
    intro j _
    split
    · exact sq_nonneg _
    next z =>
      have eq := rank_eq_zero_iff.mp (Nat.eq_zero_of_not_pos z)
      rw [eq,sub_zero,Matrix.one_mul]
      exact le_rfl
  suffices core : log ((Y.image id).card:ℝ) ≤ rate δ*(4*d) by
    rw [image_id] at core
    have r : 0 ≤ 1+log (1/δ) := by unfold rate at rn; linarith only [rn]
    have dp' := zero_lt_one.trans_le h.dp
    calc
      _ ≤ _ := core
      _ = 40000*d*(1+log (1/δ)) := by unfold rate; ring
      _ ≤ _ := by gcongr; norm_num
  refine h.pack ne id (fun y (_ : Unit) => y) (fun _ hy _ => hy)
    (fun _ _ e => e ()) good lost rn ?_
  intro j
  by_cases q : 0 < (h.Q j).rank
  · obtain ⟨C,ft,c,size,near⟩ := scalar ne dp h.small (h.ζ j) (h.phase j)
    refine Encoded.of_image ne c (fun y hy => hy.1) (size.trans ?_)
      (fun y hy t ht e _ => near y hy t ht e)
    exact le_mul_of_one_le_right rn (Nat.one_le_cast.mpr q)
  · exact Encoded.trivial (mul_nonneg rn (Nat.cast_nonneg _)) (fun _ e => q e.2)

end BabaiDiameter.LogLog.Packing.Spectral
