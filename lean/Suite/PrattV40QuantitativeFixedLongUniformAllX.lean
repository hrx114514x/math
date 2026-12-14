import Suite.PrattV40QuantitativeFixedLongUniformPower

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

def sourceWordsThrough (F : Finset ℕ) : ℕ→Finset (List ℕ)
  | 0 => {[]}
  | n+1 => {[]} ∪ F.biUnion (fun m=>(sourceWordsThrough F n).image (List.cons m))

theorem source_words_through_mem (F : Finset ℕ) :
    ∀ n (w : List ℕ),w.length≤n→(∀ m∈w,m∈F)→w∈sourceWordsThrough F n := by
  intro n
  induction n with
  | zero =>
    intro w hL hW
    have h : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    simp [sourceWordsThrough]
  | succ n ih =>
    intro w hL hW
    cases w with
    | nil => simp [sourceWordsThrough]
    | cons m w =>
      have h := ih w (by simp only [List.length_cons] at hL; omega)
        (fun a ha=>hW a (List.mem_cons_of_mem _ ha))
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨m,hW m List.mem_cons_self,Finset.mem_image.mpr ⟨w,h,rfl⟩⟩)

theorem source_positive_word_entry_le_product (w : List ℕ)
    (H : ∀ m∈w,0<m) : ∀ m∈w,m≤w.prod := by
  induction w with
  | nil => simp
  | cons m w ih =>
    intro a ha
    have htail (n : ℕ) (hn : n∈w) := H n (List.mem_cons_of_mem _ hn)
    have hpos := source_nat_prod_pos w htail
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Nat.le_mul_of_pos_right _ hpos
    · exact (ih htail a ha).trans (Nat.le_mul_of_pos_left _ (H m List.mem_cons_self))

theorem source_prod_two_le (w : List ℕ) (h : ∀ m∈w,2≤m) : 2^w.length≤w.prod := by
  induction w with
  | nil => simp
  | cons m w ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    have H := Nat.mul_le_mul (ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))) (h m List.mem_cons_self)
    exact H.trans_eq (Nat.mul_comm _ _)

theorem source_bounded_ratio_uniform_card (M : ℕ) (q : ℕ) (hq : q.Prime)
    (Z : Finset (List ℕ))
    (hZ : ∀ w∈Z,(∀ m∈w,0<m) ∧ w.prod≤M ∧
      ∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) :
    Z.card≤(sourceWordsThrough (Finset.Icc 1 M) (M+1)).card := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hW,hM,hPr⟩:=hZ w hw
  have hLen : w.length≤M+1 := by
    cases w with
    | nil => simp
    | cons m w =>
      have hm := hW m List.mem_cons_self
      have hr : 2<m*q+1 := by
        have h1 := Nat.mul_le_mul_right q (show 1≤m by omega)
        rw [Nat.one_mul] at h1
        have h2 := hq.two_le
        omega
      have H₁ (m : ℕ) (hm : m∈w) := hW m (List.mem_cons_of_mem _ hm)
      have H₂ (i : ℕ) (hi : i≤w.length) :=
        hPr (i+1) (by simp only [List.length_cons]; omega)
      have hW2 := source_all_positive_prime_word_gt_two (m*q+1) hr w H₁ H₂
      have hPL := source_prod_two_le w hW2
      have H₃ : w.length≤w.prod := (Nat.lt_two_pow_self).le.trans hPL
      have H₄ : w.prod≤(m::w).prod := Nat.le_mul_of_pos_left _ hm
      simp only [List.length_cons]
      omega
  exact source_words_through_mem _ _ w hLen (fun m hm=>
    Finset.mem_Icc.mpr ⟨hW m hm,(source_positive_word_entry_le_product w hW m hm).trans hM⟩)

theorem source_shift_uniform_long_power_all (a : ℝ) (ha : 0<a) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ X : ℝ,2≤X→
      ∀ q : ℕ,q.Prime→∀ Z : Finset (List ℕ),
        (∀ w∈Z,(∀ m∈w,0<m) ∧ (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
          (Pratt.readPrimePath q w:ℝ)≤q*X ∧ a*Real.log X≤w.length) →
        (Z.card:ℝ)≤C*X^(1-δ) := by
  obtain ⟨δ₀,C,hδ,hC,H⟩:=source_shift_uniform_long_power a ha
  obtain ⟨X₀,H₀⟩:=eventually_atTop.mp H
  let δ := min δ₀ (1/2)
  let M := Nat.ceil X₀
  let K := (sourceWordsThrough (Finset.Icc 1 M) (M+1)).card
  have hD : 0<δ := lt_min hδ (by norm_num)
  refine ⟨δ,C+(K:ℝ),hD,by linarith [Nat.cast_nonneg (α:=ℝ) K],?_⟩
  intro X hX q hq Z hZ
  have hX1 : 1≤X := by linarith
  have hPow : 1≤X^(1-δ) := Real.one_le_rpow hX1 (by linarith [min_le_right δ₀ (1/2:ℝ)])
  by_cases hL : X₀≤X
  · refine (H₀ X hL q hq Z hZ).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₀ (1/2:ℝ)])) hC.le).trans
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) K]) (by positivity))
  · have hCard : Z.card≤K := source_bounded_ratio_uniform_card M q hq Z (fun w hw=>by
      obtain ⟨hP,hPr,hU,_⟩:=hZ w hw
      have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
      have H : (q:ℝ)*(w.prod:ℝ)≤Pratt.readPrimePath q w := by exact_mod_cast source_readPrimePath_mul_prod_le q w
      have H' := le_of_mul_le_mul_left (H.trans hU) hq0
      have HM : (w.prod:ℝ)≤M := (H'.trans (le_of_not_ge hL)).trans (Nat.le_ceil _)
      exact ⟨hP,by exact_mod_cast HM,hPr⟩)
    have HK : (Z.card:ℝ)≤K := by exact_mod_cast hCard
    exact HK.trans ((show (K:ℝ)≤C+K by linarith).trans (by
      simpa using mul_le_mul_of_nonneg_left hPow (show 0≤C+(K:ℝ) by positivity)))

#print axioms source_shift_uniform_long_power_all
end
end QuantitativePratt
