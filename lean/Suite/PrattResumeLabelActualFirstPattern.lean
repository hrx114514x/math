import Suite.PrattResumeLabelMarkedExclusion
import Suite.PrattResumeLabelFirstPattern

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

def prattLabelOccupied (C κ U : ℝ) (S : Finset ℕ) (m : ℕ) : Finset ℕ :=
  S.filter (fun i => ((prattLabelBand C κ U i).filter (fun r=>r∣m)).Nonempty)

def prattLabelBeforeOmitted (S T : Finset ℕ) : Finset ℕ :=
  S.filter (fun i=>i∉T ∧ ∃ j∈T,i < j)

def prattLabelExcludedPrimes (C κ U : ℝ) (S T : Finset ℕ) : Finset ℕ :=
  (prattLabelBeforeOmitted S T).biUnion (prattLabelBand C κ U)

def prattLabelPatternWeight (C κ U : ℝ) (S T : Finset ℕ) (v : ℕ) : ℝ :=
  if ∀ r∈prattLabelExcludedPrimes C κ U S T,¬r∣v then
    prattMarkedBandWeight (fun i : {i // i∈T}=>prattLabelBand C κ U i.val) v
  else 0

theorem pratt_label_pattern_weight_unit (C κ U : ℝ) (S T : Finset ℕ) (v : ℕ) :
    |prattLabelPatternWeight C κ U S T v| ≤ 1 := by
  unfold prattLabelPatternWeight
  split
  · unfold prattMarkedBandWeight
    rw [Finset.abs_prod]
    refine Finset.prod_le_one (fun _ _=>abs_nonneg _) ?_
    intro i _
    let n := ((prattLabelBand C κ U i.val).filter (fun p=>p∣v)).card
    change |1 / ((1+n:ℕ):ℝ)| ≤ 1
    have hNP : (0:ℝ)<((1+n:ℕ):ℝ) := by positivity
    have hN : (1:ℝ)≤((1+n:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right 1 n
    rw [abs_of_nonneg (div_nonneg zero_le_one hNP.le)]
    exact (div_le_one hNP).mpr hN
  · simp

private theorem pratt_label_exclusions_characterization (C κ U : ℝ)
    (S T : Finset ℕ) (m : ℕ) :
    (∀ r∈prattLabelExcludedPrimes C κ U S T,¬r∣m) ↔
      (∀ j∈T,∀ i∈prattLabelOccupied C κ U S m,i∉T → j < i) := by
  constructor
  · intro H j hj i hi hiT
    obtain ⟨hiS,hHit⟩:=Finset.mem_filter.mp hi
    obtain ⟨r,hr⟩:=hHit
    obtain ⟨hrBand,hrD⟩:=Finset.mem_filter.mp hr
    have hne : i≠j := fun e=>hiT (e.symm ▸ hj)
    by_contra! hji
    have hij := lt_of_le_of_ne hji hne
    have rE : r∈prattLabelExcludedPrimes C κ U S T := Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_filter.mpr ⟨hiS,hiT,j,hj,hij⟩,hrBand⟩
    exact H r rE hrD
  · intro H r hr hDiv
    obtain ⟨i,hi,hrBand⟩:=Finset.mem_biUnion.mp hr
    obtain ⟨hiS,hiT,j,hj,hij⟩:=Finset.mem_filter.mp hi
    have hOcc : i∈prattLabelOccupied C κ U S m := Finset.mem_filter.mpr
      ⟨hiS,⟨r,Finset.mem_filter.mpr ⟨hrBand,hDiv⟩⟩⟩
    exact Nat.lt_asymm (H j hj i hOcc hiT) hij

/-- Exact arithmetic identity for the source's first-k indicator
    on squarefree band primes; upper bound even with repetitions. -/
theorem pratt_label_actual_first_pattern_weight (C κ U : ℝ) (hC : 2 ≤ C) (hU : 0<U)
    (S T : Finset ℕ) (k m : ℕ) (hT : T∈S.powersetCard k) :
    let F := ∑ a∈(prattLabelBandProducts C κ U T).filter (fun a=>a∣m),
      prattLabelPatternWeight C κ U S T (m/a)
    let H : ℝ := if prattLabelFirstPattern (prattLabelOccupied C κ U S m) T k then 1 else 0
    F ≤ H ∧ ((∀ i∈T,∀ r∈prattLabelBand C κ U i,¬r^2∣m) → F=H) := by
  classical
  dsimp only
  obtain ⟨hTS,hTk⟩:=Finset.mem_powersetCard.mp hT
  let B (i : {i // i∈T}) := prattLabelBand C κ U i.val
  let E := prattLabelExcludedPrimes C κ U S T
  have hP : ∀ i r,r∈B i → r.Prime := fun i r hr=>((pratt_label_band_mem C κ U i.val r).mp hr).1
  have hB : ∀ i j : {i // i∈T},i≠j → Disjoint (B i) (B j) := by
    intro i j hne
    exact pratt_label_band_separated C κ U hC hU i.val j.val (fun e=>hne (Subtype.ext e))
  have hE : ∀ r∈E,r.Prime ∧ ∀ i,r∉B i := by
    intro r hr
    obtain ⟨j,hj,hrJ⟩:=Finset.mem_biUnion.mp hr
    obtain ⟨hjS,hjT,_⟩:=Finset.mem_filter.mp hj
    refine ⟨(pratt_label_band_mem C κ U j r).mp hrJ |>.1,?_⟩
    intro i hi
    have hn : j≠i.val := fun e=>hjT (e.symm ▸ i.property)
    exact (Finset.disjoint_left.mp (pratt_label_band_separated C κ U hC hU j i.val hn)) hrJ hi
  by_cases ha : ∀ i,((B i).filter (fun r=>r∣m)).Nonempty
  · have HE := pratt_marked_exclusion_transfer B hP hB E hE m ha
    have HInd : prattLabelFirstPattern (prattLabelOccupied C κ U S m) T k ↔
        ∀ r∈E,¬r∣m := by
      have HH := pratt_label_exclusions_characterization C κ U S T m
      exact ⟨fun H=>HH.mpr H.2.2,fun H=>⟨fun i hi=>Finset.mem_filter.mpr ⟨hTS hi,ha ⟨i,hi⟩⟩,
        hTk,HH.mp H⟩⟩
    have hIE :
        (if prattLabelFirstPattern (prattLabelOccupied C κ U S m) T k then (1:ℝ) else 0)=
        (if ∀ r∈E,¬r∣m then 1 else 0) := by
      by_cases hF : prattLabelFirstPattern (prattLabelOccupied C κ U S m) T k
      · rw [if_pos hF,if_pos (HInd.mp hF)]
      · rw [if_neg hF,if_neg (fun h=>hF (HInd.mpr h))]
    have PE : prattLabelBandProducts C κ U T=prattMarkedBandProducts B := by
      ext a
      simp only [prattLabelBandProducts,prattMarkedBandProducts,Finset.mem_image,Finset.mem_univ,true_and,B]
    have RE (v : ℕ) : prattLabelPatternWeight C κ U S T v =
        (if ∀ r∈E,¬r∣v then prattMarkedBandWeight B v else 0) := by
      unfold prattLabelPatternWeight
      by_cases h : ∀ r∈E,¬r∣v
      · rw [if_pos h]
      · rw [if_neg h]
    have FE :
        (∑ a∈(prattLabelBandProducts C κ U T).filter (fun a=>a∣m),
          prattLabelPatternWeight C κ U S T (m/a)) =
        ∑ a∈(prattMarkedBandProducts B).filter (fun a=>a∣m),
          (if ∀ r∈E,¬r∣m/a then prattMarkedBandWeight B (m/a) else 0) := by
      rw [PE]
      exact Finset.sum_congr rfl (fun a _=>RE (m/a))
    constructor
    · exact FE.le.trans (HE.1.trans_eq hIE.symm)
    · intro hq
      have HE' := HE.2 (fun i r hr=>hq i.val i.property r hr)
      exact FE.trans (HE'.trans hIE.symm)
  · have H : ¬prattLabelFirstPattern (prattLabelOccupied C κ U S m) T k := by
      intro H
      apply ha
      intro i
      exact (Finset.mem_filter.mp (H.1 i.property)).2
    rw [if_neg H]
    have Hempty : ((prattLabelBandProducts C κ U T).filter (fun a=>a∣m))=∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨a,haF⟩
      obtain ⟨hProd,hD⟩ := Finset.mem_filter.mp haF
      obtain ⟨w,_,hW⟩ := Finset.mem_image.mp hProd
      apply ha
      intro i
      refine ⟨(w i).val,Finset.mem_filter.mpr ⟨(w i).property,?_⟩⟩
      apply dvd_trans _ hD
      rw [←hW]
      exact Finset.dvd_prod_of_mem (fun j=>(w j).val) (Finset.mem_univ i)
    rw [Hempty,Finset.sum_empty]
    exact ⟨le_rfl,fun _=>rfl⟩

#print axioms pratt_label_actual_first_pattern_weight
end
end Pratt
