import Suite.PrattResumeTinyGrowth
import Suite.PrattResumeTinyFrontierLength
import Suite.PrattResumePrimeWordInjective

namespace Pratt
noncomputable section
set_option maxHeartbeats 1000000

def prattTinyMark (q r : ℕ) : Bool :=
  if (Real.log (q:ℝ))^4≤(r:ℝ)/(q:ℝ) then true else false

/-- A literal choice of the first frontier, with h further tiny edges. -/
def prattTinyStopped (b : ℝ) (q h : ℕ) (w : List ℕ) : Prop :=
  prattTinyWord b q w ∧ 0 < w.length-h ∧ h ≤ w.length ∧
  (Real.log (q:ℝ))^4≤(readPrimePath q (w.take (w.length-h)):ℝ)/(q:ℝ) ∧
  ∀ i < w.length-h,(readPrimePath q (w.take i):ℝ)/(q:ℝ)<(Real.log (q:ℝ))^4

theorem pratt_tiny_word_multipliers (b : ℝ) (q : ℕ) (w : List ℕ) (h : prattTinyWord b q w) :
    ∀ m∈w,2 ≤ m := by
  induction w generalizing q with
  | nil => simp
  | cons m w ih =>
    intro k hk
    obtain rfl|hk:=List.mem_cons.mp hk
    · exact h.1
    · exact ih _ h.2.2 k hk
  
theorem pratt_tiny_stopped_frontier_reached (b : ℝ) (q h : ℕ) (w : List ℕ)
    (hW : prattTinyStopped b q h w) :
    ∃ r,prattTinyWordFirst (prattTinyMark q) q (w.take (w.length-h))=some r := by
  let v := w.take (w.length-h)
  have Hm : prattTinyMark q (readPrimePath q v) := by
    unfold prattTinyMark
    rw [if_pos hW.2.2.2.1]
  change ∃ r,(prattPrimeWordVertices q v).find? (prattTinyMark q)=some r
  cases E : (prattPrimeWordVertices q v).find? (prattTinyMark q) with
  | none =>
    have H := List.find?_eq_none.mp E
    have hm : readPrimePath q v∈prattPrimeWordVertices q v := List.mem_append_right _ (by simp)
    exact (H _ hm Hm).elim
  | some r => exact ⟨r,rfl⟩

private theorem log_two_ge_half : (1/2:ℝ)≤Real.log 2 := by
  have H := Real.log_le_sub_one_of_pos (by norm_num : 0<(1/2:ℝ))
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at H
  linarith

theorem pratt_tiny_stopped_length (b : ℝ) (q h : ℕ) (w : List ℕ)
    (hq : 1 < q) (hU : 1≤Real.log (Real.log (q:ℝ)))
    (hH : (h:ℝ)≤Real.log (Real.log (q:ℝ))) (hW : prattTinyStopped b q h w) :
    (w.length:ℝ)≤10*Real.log (Real.log (q:ℝ)) := by
  let j := w.length-h
  have hj : 0 < j := hW.2.1
  have hU' : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hj' : j-1 < j := by omega
  have H := primePath_prefrontier_length (w.take (j-1)) q hq (Real.log (q:ℝ)) hU'
    (fun m hm=>pratt_tiny_word_multipliers b q w hW.1 m (List.mem_of_mem_take hm))
    (hW.2.2.2.2 (j-1) hj')
  have hLen : (w.take (j-1)).length=j-1 := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))]
  rw [hLen] at H
  have HB := mul_le_mul_of_nonneg_left log_two_ge_half (show 0≤((j-1:ℕ):ℝ) by positivity)
  have Hr : ((j-1:ℕ):ℝ)+1+h=w.length := by
    exact_mod_cast (show j-1+1+h=w.length by unfold j; have H:=hW.2.2.1; omega)
  linarith only [H,HB,Hr,hH,hU]

theorem pratt_prime_word_vertices_length (q : ℕ) (w : List ℕ) :
    (prattPrimeWordVertices q w).length=w.length+1 := by
  induction w generalizing q with
  | nil => rfl
  | cons m w ih => rw [prattPrimeWordVertices_cons,List.length_cons,ih,List.length_cons]

theorem pratt_prime_word_vertices_index (q : ℕ) (w : List ℕ) (i : ℕ)
    (hi : i<(prattPrimeWordVertices q w).length) :
    (prattPrimeWordVertices q w)[i]=readPrimePath q (w.take i) := by
  induction w generalizing q i with
  | nil =>
    have E : i=0 := by rw [pratt_prime_word_vertices_length,List.length_nil] at hi; omega
    subst i
    rfl
  | cons m w ih =>
    simp only [prattPrimeWordVertices_cons,List.length_cons] at hi ⊢
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.getElem_cons_succ,List.take_succ_cons,readPrimePath]
      exact ih _ _ (by omega)

theorem pratt_tiny_stopped_frontier_exact (b : ℝ) (q h : ℕ) (w : List ℕ)
    (hW : prattTinyStopped b q h w) :
    prattTinyWordFirst (prattTinyMark q) q w = some (readPrimePath q (w.take (w.length-h))) := by
  let j := w.length-h
  let L := prattPrimeWordVertices q w
  have hj : j<L.length := by rw [pratt_prime_word_vertices_length]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)
  have HE : L[j]=readPrimePath q (w.take j) := pratt_prime_word_vertices_index _ _ _ _
  have HA : (L.take j).find? (prattTinyMark q)=none := by
    apply List.find?_eq_none.mpr
    intro r hr hM
    obtain ⟨i,hi,E⟩:=List.mem_iff_getElem.mp hr
    have hi' : i < j := (List.length_take .. ▸ hi).trans_le (Nat.min_le_left _ _)
    have hF := hW.2.2.2.2 i hi'
    rw [List.getElem_take] at E
    have HF := pratt_prime_word_vertices_index q w i (hi'.trans hj)
    change L[i]'(hi'.trans hj)=readPrimePath q (w.take i) at HF
    rw [HF] at E
    subst r
    simp [prattTinyMark,not_le_of_gt hF] at hM
  have HB : prattTinyMark q L[j] := by
    unfold prattTinyMark
    rw [HE,if_pos hW.2.2.2.1]
  unfold prattTinyWordFirst
  change L.find? _=some _
  rw [←List.take_append_drop j L,List.find?_append,HA]
  rw [List.drop_eq_getElem_cons hj,List.find?_cons]
  rw [HE] at HB
  simp [HB,HE,j]

#print axioms pratt_tiny_stopped_length
#print axioms pratt_tiny_stopped_frontier_exact
end
end Pratt
