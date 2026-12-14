import Suite.PrattResumeTinyConcatFibers
import Suite.PrattResumeTinySplit

namespace Pratt
open scoped BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
theorem pratt_tiny_actual_retained_strong (b τ : ℝ) (hτ : 0≤τ) (Good : ℕ→Prop)
    (h : ℕ→ℕ) 
    (hU : ∀ q,Good q → 16≤Real.log (q:ℝ))
    (hA : ∀ q,Good q → ∀ Before After : Finset (List ℕ),
      (∀ w∈Before,prattTinyBefore b q w ∧ ∀ i ≤ w.length,Good (readPrimePath q (w.take i))) →
      (∀ w∈After,prattTinyAfterEarly b q (h q) w ∧ ∀ i ≤ w.length,Good (readPrimePath q (w.take i))) →
      (∑ w∈Before,prattTinyWeight τ q w)+(∑ w∈After,prattTinyWeight τ q w)≤
        Real.sqrt (Real.sqrt (Real.log (q:ℝ))))
    (hF : ∀ q,Good q → ∀ S : Finset (List ℕ),
      (∀ w∈S,prattTinyStopped b q (h q) w ∧ ∀ i ≤ w.length,Good (readPrimePath q (w.take i))) →
      (∑ w∈S,prattTinyWeight τ q w)≤1/Real.log (q:ℝ))
    (hEnd : ∀ q,Good q → ∀ w,prattTinyStopped b q (h q) w →
      Real.log (readPrimePath q w:ℝ)≤2*Real.log (q:ℝ)) :
    ∀ n q,Good q → ∀ A : Finset (List ℕ),
      (∀ w∈A,w.length≤n ∧ prattTinyWord b q w ∧ ∀ i ≤ w.length,Good (readPrimePath q (w.take i))) →
      let B := A.filter (prattTinyBefore b q)
      let C := (A.filter fun w=>¬prattTinyBefore b q w).filter (prattTinyAfterEarly b q (h q))
      ((∑ w∈A,prattTinyWeight τ q w) ≤
        (∑ w∈B,prattTinyWeight τ q w)+(∑ w∈C,prattTinyWeight τ q w)+2/Real.sqrt (Real.log (q:ℝ))) ∧
      (∑ w∈A,prattTinyWeight τ q w)≤Real.sqrt (Real.log (q:ℝ)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq A hAW
    let U := Real.log (q:ℝ)
    have h16 : 16≤U := hU q hq
    have hpos : 0<U := by linarith
    have hqpos : 0<q := by
      by_contra! H
      have E := Nat.eq_zero_of_le_zero H
      norm_num [U,E] at h16
    let B := A.filter (prattTinyBefore b q)
    let C := (A.filter fun w=>¬prattTinyBefore b q w).filter (prattTinyAfterEarly b q (h q))
    let D := (A.filter fun w=>¬prattTinyBefore b q w).filter (fun w=>¬prattTinyAfterEarly b q (h q) w)
    have hPartition :
        (∑ w∈A,prattTinyWeight τ q w) =
          (∑ w∈B,prattTinyWeight τ q w)+(∑ w∈C,prattTinyWeight τ q w)+(∑ w∈D,prattTinyWeight τ q w) := by
      have H₁ := Finset.sum_filter_add_sum_filter_not A (prattTinyBefore b q) (prattTinyWeight τ q)
      have H₂ := Finset.sum_filter_add_sum_filter_not
        (A.filter fun w=>¬prattTinyBefore b q w) (prattTinyAfterEarly b q (h q)) (prattTinyWeight τ q)
      dsimp [B,C,D]
      linarith only [H₁,H₂]
    have hEarly := hA q hq B C
      (fun w hw=>⟨(Finset.mem_filter.mp hw).2,(hAW w (Finset.mem_filter.mp hw).1).2.2⟩)
      (fun w hw=>⟨(Finset.mem_filter.mp hw).2,(hAW w (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).2.2⟩)
    have chooseCut (w : List ℕ) (hw : w∈D) :
        ∃ a z : List ℕ,a++z=w ∧ prattTinyStopped b q (h q) a ∧
          z.length < w.length ∧ prattTinyWord b (readPrimePath q a) z := by
      obtain ⟨hw₁,hnot₂⟩:=Finset.mem_filter.mp hw
      obtain ⟨hwA,hnot₁⟩:=Finset.mem_filter.mp hw₁
      rcases pratt_tiny_first_second_split b q (h q) w hqpos (by change 1<U; linarith)
        (hAW w hwA).2.1 with H | H | ⟨a,z,H₁,H₂,_,H₃,H₄⟩
      · exact (hnot₁ H).elim
      · exact (hnot₂ H).elim
      · exact ⟨a,z,H₁,H₂,H₃,H₄⟩
    choose a z hAppend hStop hLen hTiny using chooseCut
    let pre (w : List ℕ) := if p:w∈D then a w p else []
    let tail (w : List ℕ) := if p:w∈D then z w p else []
    have hf (w : List ℕ) (hw : w∈D) : pre w++tail w=w ∧
        prattTinyStopped b q (h q) (pre w) ∧ (tail w).length<w.length ∧
        prattTinyWord b (readPrimePath q (pre w)) (tail w) := by
      simpa [pre,tail,hw] using ⟨hAppend w hw,hStop w hw,hLen w hw,hTiny w hw⟩
    have hD (w : List ℕ) (hw : w∈D) : w∈A :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
    let P := D.image pre
    have hP (p : List ℕ) (hp : p∈P) : prattTinyStopped b q (h q) p ∧
        ∀ i ≤ p.length,Good (readPrimePath q (p.take i)) := by
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
      refine ⟨(hf w hw).2.1,fun i hi=>?_⟩
      have H := (hAW w (hD w hw)).2.2 i (by rw [←(hf w hw).1,List.length_append]; omega)
      rw [←(hf w hw).1,List.take_append_eq_append_take,
        Nat.sub_eq_zero_of_le hi,List.take_zero,List.append_nil] at H
      exact H
    have hGoodP (p : List ℕ) (hp : p∈P) : Good (readPrimePath q p) := by
      simpa only [List.take_length] using (hP p hp).2 p.length le_rfl
    have hPosP (p : List ℕ) (hp : p∈P) : 0<readPrimePath q p := by
      have H := hU _ (hGoodP p hp)
      by_contra! HH
      have E := Nat.eq_zero_of_le_zero HH
      norm_num [E] at H
    have HP : (∑ p∈P,prattTinyWeight τ q p)≤1/U := hF q hq P hP
    let V (p : List ℕ) := (D.filter fun w=>pre w=p).image tail
    have hV (p : List ℕ) (hp : p∈P) : 
        (∑ v∈V p,prattTinyWeight τ (readPrimePath q p) v)≤2*Real.sqrt U := by
      by_cases HV : V p=∅
      · rw [HV,Finset.sum_empty]
        positivity
      have H (v : List ℕ) (hv : v∈V p) : v.length<n ∧
          prattTinyWord b (readPrimePath q p) v ∧
          ∀ i ≤ v.length,Good (readPrimePath (readPrimePath q p) (v.take i)) := by
        obtain ⟨w,hwFilter,rfl⟩:=Finset.mem_image.mp hv
        obtain ⟨hw,EP⟩:=Finset.mem_filter.mp hwFilter
        subst p
        refine ⟨(hf w hw).2.2.1.trans_le (hAW w (hD w hw)).1,(hf w hw).2.2.2,fun i hi=>?_⟩
        have H := (hAW w (hD w hw)).2.2 ((pre w).length+i)
          (by have E:=congrArg List.length (hf w hw).1; rw [List.length_append] at E; omega)
        have E : w.take ((pre w).length+i) = pre w++(tail w).take i := by
          conv_lhs => arg 2; rw [←(hf w hw).1]
          rw [List.take_append_eq_append_take,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
        rwa [E,readPrimePath_append] at H
      obtain ⟨v,hv⟩:=Finset.nonempty_iff_ne_empty.mpr HV
      have hn : n-1<n := by have HH := (H v hv).1; omega
      have HH := (ih (n-1) hn (readPrimePath q p) (hGoodP p hp) (V p)
        (fun w hw=>⟨by have E := (H w hw).1; omega,(H w hw).2⟩)).2
      apply HH.trans ((Real.sqrt_le_sqrt (hEnd q hq p (hP p hp).1)).trans ?_)
      rw [Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
        (Real.sqrt_nonneg _)
    have HD : ∑ w∈D,prattTinyWeight τ q w ≤ 2/Real.sqrt U := calc
      _ = ∑ p∈P,prattTinyWeight τ q p*(∑ v∈V p,prattTinyWeight τ (readPrimePath q p) v) :=
        pratt_tiny_concat_fibers τ q D pre tail (fun w hw=>(hf w hw).1) hPosP
      _ ≤ ∑ p∈P,prattTinyWeight τ q p*(2*Real.sqrt U) :=
        Finset.sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_left (hV p hp) (by unfold prattTinyWeight; positivity))
      _ = (∑ p∈P,prattTinyWeight τ q p)*(2*Real.sqrt U) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1/U)*(2*Real.sqrt U) := mul_le_mul_of_nonneg_right HP (by positivity)
      _ = _ := by
        rw [←Real.sq_sqrt hpos.le]
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
        nlinarith only [Real.sq_sqrt hpos.le]
    let s := Real.sqrt U
    have hs : 0<s := Real.sqrt_pos.mpr hpos
    have hs2 : s^2=U := Real.sq_sqrt hpos.le
    have hs4 : 4≤s := by nlinarith only [hs.le,hs2,h16]
    have hsA : Real.sqrt s≤s/2 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith [mul_nonneg (show 0≤s-4 by linarith) hs.le]⟩
    have hsD : 2/s≤s/2 := by
      apply (div_le_iff₀ hs).mpr
      nlinarith only [hs4,hs.le]
    dsimp only
    rw [hPartition]
    refine ⟨add_le_add_left HD _,?_⟩
    change _ ≤ s
    change _ ≤ Real.sqrt s at hEarly
    change _ ≤ 2/s at HD
    linarith only [hEarly,HD,hsA,hsD]

#print axioms pratt_tiny_actual_retained_strong
end
end Pratt
