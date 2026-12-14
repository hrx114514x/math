import Suite.PrattV40QuantitativeSourceFixedStartGeometricMass
import Suite.PrattV40QuantitativeSourceFixedStartColumnAggregate
import Suite.PrattV40QuantitativeSourceFixedStartExplicitSmall
import Suite.PrattV40QuantitativeCutoffStateCount
import Suite.PrattV40QuantitativeFixedLongUniformPower

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_fixed_start_all_weight_bound (q : ℕ) (hq : q.Prime) (s A : ℝ)
    (hs : 1<s) (hA : 0<A) (y : ℕ)
    (Hlarge : ∀ q : ℕ,q.Prime→y<q→∀ Z : Finset (List ℕ),
      (∀ w∈Z,(∀ m∈w,2≤m) ∧ ∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) →
      ∑ w∈Z,Pratt.prattFKLChainWeight s w≤A)
    (Z : Finset (List ℕ)) (hZ : ∀ w∈Z,(∀ m∈w,0<m) ∧
      ∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) :
    (∑ w∈Z,Pratt.prattFKLChainWeight s w)≤2*max A 1*(1+1/(s-1))^(y+1) := by
  let B := max A 1*(1+1/(s-1))^(y+1)
  have HR := Pratt.source_fkl_small_start_extension_explicit s A hs hA y Hlarge
  by_cases hq2 : 2<q
  · have H := HR q hq Z (fun w hw=>⟨source_all_positive_prime_word_gt_two q hq2 w
      (hZ w hw).1 (hZ w hw).2,(hZ w hw).2⟩)
    have hK : 0<1+1/(s-1) := by linarith [one_div_pos.mpr (show 0<s-1 by linarith)]
    have hB : 0≤B := mul_nonneg (by linarith [le_max_right A (1:ℝ)]) (pow_nonneg hK.le _)
    exact H.trans (by dsimp [B] at hB; linarith)
  · have hqTwo : q=2 := by have H := hq.two_le; omega
    subst q
    let E (l : List ℕ) := l.head?=some 1
    let Z₁ := Z.filter E
    let Z₂ := Z.filter (fun l=>¬E l)
    have hZ₂ (w : List ℕ) (hw : w∈Z₂) :
        (∀ m∈w,2≤m) ∧ ∀ i≤w.length,(Pratt.readPrimePath 2 (w.take i)).Prime := by
      obtain ⟨hw,hN⟩ := Finset.mem_filter.mp hw
      refine ⟨?_,(hZ w hw).2⟩
      cases w with
      | nil => simp
      | cons m l =>
        have hm0 := (hZ (m::l) hw).1 m List.mem_cons_self
        have hm1 : m≠1 := by simpa [E] using hN
        have hm : 2≤m := by omega
        have hr : 2<m*2+1 := by omega
        have H := source_all_positive_prime_word_gt_two (m*2+1) hr l
          (fun n hn=>(hZ (m::l) hw).1 n (List.mem_cons_of_mem _ hn))
          (fun i hi=>(hZ (m::l) hw).2 (i+1) (by simp; omega))
        intro n hn
        rcases List.mem_cons.mp hn with rfl|hn
        · exact hm
        · exact H n hn
    have hZ₁ (w : List ℕ) (hw : w∈Z₁) : 1::w.tail=w := by
      obtain ⟨hw,hE⟩ := Finset.mem_filter.mp hw
      cases w with
      | nil => simp [E] at hE
      | cons m l =>
        have hm : m=1 := by simpa [E] using hE
        subst m
        rfl
    let Z' := Z₁.image List.tail
    have hZ' (w : List ℕ) (hw : w∈Z') :
        (∀ m∈w,2≤m) ∧ ∀ i≤w.length,(Pratt.readPrimePath 3 (w.take i)).Prime := by
      obtain ⟨l,hl,he⟩ := Finset.mem_image.mp hw
      have H := hZ l (Finset.mem_filter.mp hl).1
      have H₁ : 1::w=l := by rw [←he]; exact hZ₁ l hl
      rw [←H₁] at H
      have H₂ (i : ℕ) (hi : i≤w.length) := H.2 (i+1) (by simp; omega)
      exact ⟨source_all_positive_prime_word_gt_two 3 (by decide) w
        (fun m hm=>H.1 m (List.mem_cons_of_mem _ hm)) H₂,H₂⟩
    have H₁ := HR 3 (by decide) Z' hZ'
    have H₂ := HR 2 Nat.prime_two Z₂ hZ₂
    have hSum : (∑ w∈Z₁,Pratt.prattFKLChainWeight s w) =
        ∑ w∈Z',Pratt.prattFKLChainWeight s w := by
      have hI : ∀ a∈Z₁,∀ b∈Z₁,List.tail a=List.tail b→a=b := by
        intro a ha b hb H
        exact (hZ₁ a ha).symm.trans ((congrArg (List.cons 1) H).trans (hZ₁ b hb))
      change _=∑ w∈Z₁.image List.tail,Pratt.prattFKLChainWeight s w
      rw [Finset.sum_image hI]
      apply Finset.sum_congr rfl
      intro w hw
      conv_lhs => rw [←hZ₁ w hw]
      simp [Pratt.prattFKLChainWeight]
    have hSumTop := Finset.sum_filter_add_sum_filter_not Z E (Pratt.prattFKLChainWeight s)
    rw [←hSumTop]
    rw [show 2*max A 1*(1+1/(s-1))^(y+1)=2*B by dsimp only [B]; ring]
    change (∑ w∈Z₁,Pratt.prattFKLChainWeight s w)+(∑ w∈Z₂,Pratt.prattFKLChainWeight s w)≤2*B
    have H₁' : (∑ w∈Z₁,Pratt.prattFKLChainWeight s w)≤B := by
      rw [hSum]
      exact H₁
    have H₂' : (∑ w∈Z₂,Pratt.prattFKLChainWeight s w)≤B := H₂
    exact (add_le_add H₁' H₂').trans_eq (by ring)

theorem source_fixed_start_large_weight_of_block
    (y : ℕ) (hy : 2≤y) (s C x : ℝ) (B : ℕ)
    (hB : 1≤B) (hC : 0≤C) (hx : 0<x) (hx1 : x≤1) (hCB : C*B≤x/32)
    (Hfull : ∀ (P S : Finset ℕ) (hp : ∀ p∈P,p.Prime)
      [∀ p : P, Fact p.val.Prime],sourceAllPrimesThrough P y→(∀ m∈S,2≤m) →
      ∀ b : Pratt.PrattFKLState P,∀ h : ℕ,
        (∑ t : ShiftHistory P S hp h b,shiftWordWeight s (shiftHistoryWord hp h b t))≤
          (ENNReal.ofReal (Real.exp C))^h)
    (Hblock : ∀ (P S : Finset ℕ) (hp : ∀ p∈P,p.Prime)
      [∀ p : P, Fact p.val.Prime],sourceAllPrimesThrough P y→(∀ m∈S,2≤m) →
      ∀ b : Pratt.PrattFKLState P,
        (∑ t : ShiftHistory P S hp B b,shiftWordWeight s (shiftHistoryWord hp B b t))≤
          ENNReal.ofReal (1-x/8)) :
    ∀ q : ℕ,q.Prime→y<q→∀ Z : Finset (List ℕ),
      (∀ w∈Z,(∀ m∈w,2≤m) ∧ ∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) →
      ∑ w∈Z,Pratt.prattFKLChainWeight s w≤Real.exp (5*(y:ℝ))*(16*(B:ℝ)/x) := by
  intro q hq hqy Z hZ
  let P := sourceCutoffPrimeSet y
  let S := Z.biUnion (fun w=>w.toFinset)
  let I := Z.image List.length
  let Pexact := sourceCutoffPrimeSet_exact y
  have hP (p : ℕ) (hp : p∈P) := (Pexact p |>.mp hp).1
  letI (p : P) : Fact p.val.Prime := ⟨hP p.val p.prop⟩
  have hS (m : ℕ) (hm : m∈S) : 2≤m := by
    obtain ⟨w,hw,hm⟩:=Finset.mem_biUnion.mp hm
    exact (hZ w hw).1 m (List.mem_toFinset.mp hm)
  have Hmass := source_block_geometric_total_mass P S hP s C x B hB hC hx hx1 hCB
    (Hfull P S hP Pexact hS) (Hblock P S hP Pexact hS)
  have hCount := source_cutoff_actual_state_count y hy P hP Pexact
  have hR (h : ℕ) (hh : h∈I) :
      (∑ w∈Z.filter (fun w=>w.length=h),shiftWordWeight s w)≤
        ∑ b : Pratt.PrattFKLState P,∑ t : ShiftHistory P S hP h b,
          shiftWordWeight s (shiftHistoryWord hP h b t) := by
    have H := source_shift_column_transfer_row_sum P S hP q h s (fun _=>True)
      (Z.filter (fun w=>w.length=h)) (fun w hw=>by
        obtain ⟨hw,hlen⟩:=Finset.mem_filter.mp hw
        obtain ⟨hW,hPr⟩:=hZ w hw
        refine ⟨hlen,fun m hm=>Finset.mem_biUnion.mpr ⟨w,hw,List.mem_toFinset.mpr hm⟩,?_,True.intro⟩
        intro i hi p hp hd
        have hpPr := hPr i hi
        have hLt := hqy.trans_le (source_route_label_above_start q w hW i hi)
        have he := Nat.prime_eq_prime_of_dvd_pow (hP _ hp) hpPr
          (by simpa using hd : p∣(Pratt.readPrimePath q (w.take i))^1)
        have hpY : p≤y := by exact_mod_cast (Pexact p |>.mp hp).2
        omega)
    simpa using H
  have hSum : (∑ w∈Z,shiftWordWeight s w)≤ENNReal.ofReal (Real.exp (5*(y:ℝ))*(16*(B:ℝ)/x)) := by
    rw [←Finset.sum_fiberwise_of_maps_to (show ∀ w∈Z,w.length∈I from fun w hw=>Finset.mem_image_of_mem _ hw)]
    refine (Finset.sum_le_sum hR).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (fun b _=>Hmass b I)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCount (by positivity))
  simp_rw [source_fixed_weight_eq_real] at hSum
  have hNN (w : List ℕ) (_ : w∈Z) : 0≤Pratt.prattFKLChainWeight s w :=
    Pratt.fkl_word_weight_nonneg _ (fun _=>by positivity) w
  rw [←ENNReal.ofReal_sum_of_nonneg hNN] at hSum
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hSum

#print axioms source_fixed_start_all_weight_bound
#print axioms source_fixed_start_large_weight_of_block
end
end QuantitativePratt
