import BabaiDiameter.Models.Shrink

/-! Only elements in the prescribed word ball need short noncommuting
conjugates. Every input to a balanced merge or a quadratic improvement
is checked against that radius. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Window
open Matrix Vtlean.NonVN Finset
open scoped Matrix.Norms.L2Operator commutatorElement
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  {A : Finset G} {U : UnitaryAction G I} {ι : Type*} {E : ι → Matrix I I ℂ}
  {H K L R b : ℝ} {j : ℕ}

structure LocalMerge (A : Finset G) (U : UnitaryAction G I) (E : ι → Matrix I I ℂ)
    (H K L : ℝ) : Prop where
  hp : 0 ≤ H
  fits : H ≤ K
  lp : 0 ≤ L
  conjugate : ∀ x ∈ ball A K, ∀ y ∈ ball A K, x ≠ 1 → y ≠ 1 →
    ∃ g ∈ ball A H, ⁅x,g*y*g⁻¹⁆ ≠ 1
  idem : ∀ i, E i * E i = E i
  contractive : ∀ i, ‖E i‖ ≤ 1
  almost : ∀ i, ∀ x ∈ ball A K, U.leak (E i) x ≤ L

namespace LocalMerge
variable (h : LocalMerge A U E H K L)
include h

theorem merge {x y : G} (rp : 0 ≤ R) (fit : R ≤ K)
    (hx : x ∈ ball A R) (hy : y ∈ ball A R) (nx : x ≠ 1) (ny : y ≠ 1) :
    ∃ g ∈ ball A H, ⁅x,g*y*g⁻¹⁆ ≠ 1 ∧ ⁅x,g*y*g⁻¹⁆ ∈ ball A (4*R + 4*H) ∧
      ∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
        U.motion (E i) ⁅x,g*y*g⁻¹⁆ ≤
          2 * U.defect (E i) x z * U.defect (E i) y w + 24*L := by
  obtain ⟨g,hg,ne⟩ := h.conjugate x (ball_mono fit hx) y (ball_mono fit hy) nx ny
  exact ⟨g,hg,ne,commutator_word h.hp rp hx hy hg,
    fun i z w hz hw => U.motion_merge _ x y g z w (h.idem i) (h.contractive i) hz hw
      (h.almost i _ (ball_mono fit hx)) (h.almost i _ (ball_mono fit hy))
      (h.almost i _ (ball_mono h.fits hg))⟩

theorem balanced (rp : 0 ≤ R) (bp : 0 ≤ b) (fit : mergeRadius H R j ≤ K)
    (T : Finset ι) (ne : T.Nonempty) (num : T.card ≤ 2^j)
    (start : ∀ i ∈ T, ∃ x ∈ ball A R, x ≠ 1 ∧ U.motion (E i) x ≤ b) :
    ∃ x ∈ ball A (mergeRadius H R j), x ≠ 1 ∧ ∀ i ∈ T, U.motion (E i) x ≤ mergeError L b j := by
  classical
  have lp := h.lp
  have hp := h.hp
  induction j generalizing T with
  | zero =>
    obtain ⟨i,hi⟩ := ne
    obtain ⟨x,hx,nx,close⟩ := start _ hi
    refine ⟨x,by simpa [mergeRadius] using hx,nx,?_⟩
    intro a ha
    have eq := card_le_one.mp num a ha i hi
    subst a
    simpa [mergeError] using close
  | succ j ih =>
    have mono := mergeRadius_mono hp rp (Nat.le_succ j)
    have fit' := mono.trans fit
    by_cases small : T.card ≤ 2^j
    · obtain ⟨x,hx,nx,close⟩ := ih fit' T ne small start
      refine ⟨x,ball_mono mono hx,nx,fun i hi => (close i hi).trans ?_⟩
      unfold mergeError
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ _)) (by positivity : 0 ≤ b + 8 * L)) _
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq (le_of_not_ge small)
    have diff := card_sdiff_of_subset sub
    rw [pow_succ] at num
    obtain ⟨x,hx,nx,fx⟩ := ih fit' S (Finset.card_pos.mp (by rw [card]; positivity)) card.le
      (fun i hi => start i (sub hi))
    obtain ⟨y,hy,ny,fy⟩ := ih fit' (T \ S) (Finset.card_pos.mp (by omega)) (by omega)
      (fun i hi => start i (sdiff_subset hi))
    have pos := mergeRadius_pos hp rp j
    obtain ⟨g,_,nonzero,word,est⟩ := h.merge pos fit' hx hy nx ny
    refine ⟨_,ball_mono ((mergeRadius_step H R j).trans (by linarith)) word,nonzero,?_⟩
    intro i hi
    apply (est i 1 1 norm_one norm_one).trans
    have bound : 2 * U.defect (E i) x 1 * U.defect (E i) y 1 ≤ 4 * mergeError L b j := by
      have dx : 0 ≤ U.defect (E i) x 1 := norm_nonneg _
      have dy : 0 ≤ U.defect (E i) y 1 := norm_nonneg _
      by_cases hs : i ∈ S
      · have m := mul_le_mul_of_nonneg_left (U.defect_le (E i) y 1 (h.contractive i) norm_one) dx
        have f := fx i hs
        unfold UnitaryAction.motion at f
        linarith only [m,f]
      · have m := mul_le_mul_of_nonneg_right (U.defect_le (E i) x 1 (h.contractive i) norm_one) dy
        have f := fy i (mem_sdiff.mpr ⟨hi,hs⟩)
        unfold UnitaryAction.motion at f
        linarith only [m,f]
    apply (add_le_add_left bound (24 * L)).trans
    unfold mergeError
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem improve (rp : 0 ≤ R) (fit : mergeRadius H R (j+1) ≤ K)
    (ls : L ≤ 1/384) (i : ι) {x : G} (word : x ∈ ball A R) (nx : x ≠ 1)
    {z : ℂ} (hz : ‖z‖ = 1) (initial : ‖E i * U.shift x z * E i‖ ≤ 1 / 10000) :
    ∃ y ∈ ball A (mergeRadius H R (j+1)), y ≠ 1 ∧ U.motion (E i) y ≤ shrinkBound L (j+1) := by
  have step (m : ℕ) (fm : mergeRadius H R (m+1) ≤ K)
      {w : G} (hw : w ∈ ball A (mergeRadius H R m)) (nw : w ≠ 1)
      {c : ℂ} (hc : ‖c‖ = 1) (small : U.defect (E i) w c ≤ shrinkBound L m) :
      ∃ y ∈ ball A (mergeRadius H R (m+1)), y ≠ 1 ∧ U.motion (E i) y ≤ shrinkBound L (m+1) := by
    have hp := h.hp
    have cap := (mergeRadius_mono hp rp (Nat.le_succ m)).trans fm
    obtain ⟨g,_,nonzero,len,err⟩ := h.merge (mergeRadius_pos hp rp m) cap hw hw nw nw
    refine ⟨_,ball_mono ((mergeRadius_step H R m).trans (by linarith)) len,nonzero,?_⟩
    apply (err i c c hc hc).trans
    apply le_trans _ (shrink_step h.lp ls m)
    have sq := pow_le_pow_left₀ (by exact norm_nonneg _ : 0 ≤ U.defect (E i) w c) small 2
    linarith only [sq]
  induction j with
  | zero =>
    have zero : mergeRadius H R 0 = R := by simp [mergeRadius]
    have bound := (mergeRadius_mono h.hp rp (Nat.le_succ 0)).trans fit
    rw [zero] at bound
    exact step 0 fit (by rwa [zero] : x ∈ ball A (mergeRadius H R 0)) nx hz
      ((U.defect_compression _ x z (h.idem i) (h.contractive i)).trans
        ((add_le_add initial (h.almost i _ (ball_mono bound word))).trans (shrink_start h.lp)))
  | succ j ih =>
    obtain ⟨y,hw,nw,small⟩ := ih ((mergeRadius_mono h.hp rp (Nat.le_succ _)).trans fit)
    exact step (j+1) fit hw nw norm_one small

theorem chain (rp : 0 ≤ R) (fit : mergeRadius H R j ≤ K)
    (stable : 2 * b^2 + 24*L ≤ b)
    {x : G} (word : x ∈ ball A R) (nx : x ≠ 1) (small : ∀ i, U.motion (E i) x ≤ b) :
    ∃ f g : ℕ → G, f 0 = x ∧
      (∀ m < j, g m ∈ ball A H ∧ f (m+1) = ⁅f m,g m * f m * (g m)⁻¹⁆) ∧
      ∀ m ≤ j, f m ∈ ball A K ∧ f m ≠ 1 ∧ ∀ i, U.motion (E i) (f m) ≤ b := by
  classical
  have pick (w : G) : ∃ g ∈ ball A H, w ∈ ball A K → w ≠ 1 → ⁅w,g*w*g⁻¹⁆ ≠ 1 := by
    by_cases ok : w ∈ ball A K ∧ w ≠ 1
    · obtain ⟨g,hg,ne⟩ := h.conjugate w ok.1 w ok.1 ok.2 ok.2
      exact ⟨g,hg,fun _ _ => ne⟩
    exact ⟨1,one_ball _ _,fun hw nw => (ok ⟨hw,nw⟩).elim⟩
  choose c short nz using pick
  let step := fun w : G => ⁅w,c w*w*(c w)⁻¹⁆
  let f := fun m : ℕ => step^[m] x
  let g := fun m => c (f m)
  have term (m : ℕ) : f (m+1) = ⁅f m,g m * f m * (g m)⁻¹⁆ :=
    Function.iterate_succ_apply' step m x
  refine ⟨f,g,rfl,fun m _ => ⟨short _,term _⟩,?_⟩
  intro m le
  have aux : f m ∈ ball A (mergeRadius H R m) ∧ f m ≠ 1 ∧ ∀ i, U.motion (E i) (f m) ≤ b := by
    induction m with
    | zero =>
      rw [show f 0 = x from rfl]
      exact ⟨by simpa [mergeRadius] using word,nx,small⟩
    | succ m ih =>
      have bound := (Nat.le_succ m).trans le
      obtain ⟨hw,nw,sm⟩ := ih bound
      have hp := h.hp
      have cap := (mergeRadius_mono hp rp bound).trans fit
      have hm : g m ∈ ball A H := short _
      rw [term]
      refine ⟨ball_mono ((mergeRadius_step H R m).trans (by linarith))
        (commutator_word hp (mergeRadius_pos hp rp m) hw hw hm),nz _ (ball_mono cap hw) nw,?_⟩
      intro i
      have leak := h.almost i _ (ball_mono cap hw)
      apply (U.motion_merge _ _ _ _ 1 1 (h.idem i) (h.contractive i) norm_one norm_one leak leak
        (h.almost i _ (ball_mono h.fits hm))).trans
      have sq := pow_le_pow_left₀ (by exact norm_nonneg _ : 0 ≤ U.motion (E i) (f m)) (sm i) 2
      unfold UnitaryAction.motion at sq
      linarith only [sq,stable]
  exact ⟨ball_mono ((mergeRadius_mono h.hp rp le).trans fit) aux.1,aux.2⟩

end LocalMerge
end BabaiDiameter.LogLog.Window
