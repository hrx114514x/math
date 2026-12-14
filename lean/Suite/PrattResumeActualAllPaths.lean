import Suite.PrattResumeActualBlockDecompose
import Suite.PrattResumeTiltedConcatFibers

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2700000

private theorem pratt_tilted_nonneg_of_good (σ : ℕ) (τ : ℝ)
    (hτ : 0≤τ) (G : ℕ→Prop) (hG : ∀ q,G q→1<q)
    (q : ℕ) (hq : G q) (w : List ℕ) (hw : prattGoodPath G q w) :
    0≤prattTiltedWord σ τ q w := by
  unfold prattTiltedWord
  exact div_nonneg (mul_nonneg (pow_nonneg hτ _) (pratt_log_weight_pos σ _ (hG _ (pratt_good_path_end hw))).le)
    (pratt_log_weight_pos σ _ (hG _ hq)).le

theorem pratt_actual_block_series (σ : ℕ) (τ b : ℝ) (hτ : 0≤τ) (G : ℕ→Prop)
    (hG : ∀ q,G q→1<q)
    (HB : ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,prattGoodPath G q w ∧ prattBlockWord b q w) →
      ∑ w∈W,prattTiltedWord σ τ q w≤1/2) :
    ∀ n q, G q → ∀ W : Finset (List ℕ),
      (∀ w∈W,w.length≤n ∧ prattGoodPath G q w ∧ (w=[] ∨ prattLargeFirst b q w)) →
      ∑ w∈W,prattTiltedWord σ τ q w ≤ 2 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq W hW
    let V := W.erase []
    have hSub : V⊆W := Finset.erase_subset _ _
    have chooseCut (w : List ℕ) (hw : w∈V) :
        ∃ a z : List ℕ,a++z=w ∧ prattBlockWord b q a ∧ z.length<w.length ∧
          (z=[] ∨ prattLargeFirst b (readPrimePath q a) z) := by
      exact pratt_actual_first_block_split b q w (hW w (hSub hw)).2.1.1
        ((hW w (hSub hw)).2.2.resolve_left (Finset.ne_of_mem_erase hw))
    choose a z hS hA hL hZ using chooseCut
    let pre (w : List ℕ) := if p:w∈V then a w p else []
    let tail (w : List ℕ) := if p:w∈V then z w p else []
    have hf (w : List ℕ) (hw : w∈V) : pre w++tail w=w ∧ prattBlockWord b q (pre w) ∧
        (tail w).length<w.length ∧ (tail w=[] ∨ prattLargeFirst b (readPrimePath q (pre w)) (tail w)) := by
      simpa [pre,tail,hw] using ⟨hS w hw,hA w hw,hL w hw,hZ w hw⟩
    let P := V.image pre
    have hGoodParts (w : List ℕ) (hw : w∈V) :
        prattGoodPath G q (pre w) ∧ prattGoodPath G (readPrimePath q (pre w)) (tail w) := by
      apply pratt_good_concat_parts
      rw [(hf w hw).1]
      exact (hW w (hSub hw)).2.1
    have hP (p : List ℕ) (hp : p∈P) : prattGoodPath G q p ∧ prattBlockWord b q p := by
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
      exact ⟨(hGoodParts w hw).1,(hf w hw).2.1⟩
    have hPq (p : List ℕ) (hp : p∈P) : 1<readPrimePath q p :=
      hG _ (pratt_good_path_end (hP p hp).1)
    let F (p : List ℕ) := (V.filter (fun w=>pre w=p)).image tail
    have hF (p : List ℕ) (hp : p∈P) :
        ∑ z∈F p,prattTiltedWord σ τ (readPrimePath q p) z≤2 := by
      by_cases HE : F p=∅
      · simp [HE]
      have HR (z' : List ℕ) (hz' : z'∈F p) :
          z'.length<n ∧ prattGoodPath G (readPrimePath q p) z' ∧
          (z'=[] ∨ prattLargeFirst b (readPrimePath q p) z') := by
        obtain ⟨w,hwF,rfl⟩:=Finset.mem_image.mp hz'
        obtain ⟨hw,EP⟩:=Finset.mem_filter.mp hwF
        subst p
        exact ⟨(hf w hw).2.2.1.trans_le (hW w (hSub hw)).1,
          (hGoodParts w hw).2,(hf w hw).2.2.2⟩
      obtain ⟨z',hz'⟩:=Finset.nonempty_iff_ne_empty.mpr HE
      have hn : n-1<n := by have HH := (HR z' hz').1; omega
      exact ih (n-1) hn _ (pratt_good_path_end (hP p hp).1) (F p)
        (fun v hv=>⟨by have H := (HR v hv).1; omega,(HR v hv).2⟩)
    have HV : ∑ w∈V,prattTiltedWord σ τ q w≤1 := calc
        _ = ∑ p∈P,prattTiltedWord σ τ q p*(∑ z∈F p,prattTiltedWord σ τ (readPrimePath q p) z) :=
          pratt_tilted_concat_fibers σ τ q V pre tail (fun w hw=>(hf w hw).1) hPq
        _ ≤ ∑ p∈P,prattTiltedWord σ τ q p*2 :=
          Finset.sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_left (hF p hp)
            (pratt_tilted_nonneg_of_good σ τ hτ G hG q hq p (hP p hp).1))
        _ = (∑ p∈P,prattTiltedWord σ τ q p)*2 := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := by
          have H := HB q hq P hP
          linarith only [H]
    by_cases HE : ([]:List ℕ)∈W
    · rw [←Finset.sum_erase_add _ _ HE]
      change (∑ w∈V,prattTiltedWord σ τ q w)+prattTiltedWord σ τ q []≤_
      have H : prattTiltedWord σ τ q []=1 := by
        simp [prattTiltedWord,readPrimePath,(pratt_log_weight_pos σ q (hG q hq)).ne']
      linarith only [H,HV]
    · have E : V=W := Finset.erase_eq_of_not_mem HE
      rw [E] at HV
      exact HV.trans (by norm_num)

theorem pratt_actual_all_path_mass (σ : ℕ) (τ b : ℝ) (hτ : 0≤τ) (G : ℕ→Prop)
    (hG : ∀ q,G q→1<q)
    (HB : ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,prattGoodPath G q w ∧ prattBlockWord b q w) →
      ∑ w∈W,prattTiltedWord σ τ q w≤1/2)
    (HT : ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,prattGoodPath G q w ∧ prattTinyWord b q w) →
      ∑ w∈W,prattTinyWeight τ q w≤Real.sqrt (Real.log (q:ℝ)))
    (q : ℕ) (hq : G q) (W : Finset (List ℕ)) (hW : ∀ w∈W,prattGoodPath G q w) :
    ∑ w∈W,prattTiltedWord σ τ q w ≤ 2*Real.sqrt (Real.log (q:ℝ)) := by
  classical
  have chooseCut (w : List ℕ) (hw : w∈W) :
      ∃ a z : List ℕ,a++z=w ∧ prattTinyWord b q a ∧
        (z=[] ∨ prattLargeFirst b (readPrimePath q a) z) :=
    pratt_actual_initial_split b q w (hW w hw).1
  choose a z hS hA hZ using chooseCut
  let pre (w : List ℕ) := if p:w∈W then a w p else []
  let tail (w : List ℕ) := if p:w∈W then z w p else []
  have hf (w : List ℕ) (hw : w∈W) : pre w++tail w=w ∧ prattTinyWord b q (pre w) ∧
      (tail w=[] ∨ prattLargeFirst b (readPrimePath q (pre w)) (tail w)) := by
    simpa [pre,tail,hw] using ⟨hS w hw,hA w hw,hZ w hw⟩
  let P := W.image pre
  have hGoodParts (w : List ℕ) (hw : w∈W) :
      prattGoodPath G q (pre w) ∧ prattGoodPath G (readPrimePath q (pre w)) (tail w) := by
    apply pratt_good_concat_parts
    rw [(hf w hw).1]
    exact hW w hw
  have hP (p : List ℕ) (hp : p∈P) : prattGoodPath G q p ∧ prattTinyWord b q p := by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
    exact ⟨(hGoodParts w hw).1,(hf w hw).2.1⟩
  have hPq (p : List ℕ) (hp : p∈P) : 1<readPrimePath q p :=
    hG _ (pratt_good_path_end (hP p hp).1)
  let F (p : List ℕ) := (W.filter (fun w=>pre w=p)).image tail
  have hF (p : List ℕ) (hp : p∈P) :
      ∑ z'∈F p,prattTiltedWord σ τ (readPrimePath q p) z'≤2 := by
    apply pratt_actual_block_series σ τ b hτ G hG HB ((F p).image List.length |>.sup id)
      _ (pratt_good_path_end (hP p hp).1) (F p)
    intro z' hz'
    have hLen : z'.length≤((F p).image List.length).sup id :=
      Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hz')
    obtain ⟨w,hwF,E⟩:=Finset.mem_image.mp hz'
    subst z'
    obtain ⟨hw,EP⟩:=Finset.mem_filter.mp hwF
    subst p
    exact ⟨hLen,(hGoodParts w hw).2,(hf w hw).2.2⟩
  calc
    _ = ∑ p∈P,prattTiltedWord σ τ q p*(∑ z'∈F p,prattTiltedWord σ τ (readPrimePath q p) z') :=
      pratt_tilted_concat_fibers σ τ q W pre tail (fun w hw=>(hf w hw).1) hPq
    _ ≤ ∑ p∈P,prattTiltedWord σ τ q p*2 :=
      Finset.sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_left (hF p hp)
        (pratt_tilted_nonneg_of_good σ τ hτ G hG q hq p (hP p hp).1))
    _ = (∑ p∈P,prattTiltedWord σ τ q p)*2 := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ p∈P,prattTinyWeight τ q p)*2 := mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum (fun p hp=>pratt_tilted_word_le_tiny σ τ q p hτ (hG q hq)
        (pratt_good_path_increasing (hP p hp).1))) (by norm_num)
    _ ≤ _ := by have H := HT q hq P hP; linarith only [H]

#print axioms pratt_actual_all_path_mass
end
end Pratt
