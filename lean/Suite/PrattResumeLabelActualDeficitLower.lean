import Suite.PrattResumeLabelLargeTailMassMain
import Suite.PrattResumeLabelMarkovWordCost
import Suite.PrattResumeLabelDeficit

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelRelativeOccurrence (p q : ℕ) : ℝ :=
  ((prattOccurrences p q).card:ℝ)/Real.log (p:ℝ)

def prattActualMissingMass (c : ℕ→ℝ) (p : ℕ) : ℝ :=
  ∑' q,max 0 (c q-prattLabelRelativeOccurrence p q)

theorem pratt_infinite_deficit_lower (c v : ℕ→ℝ) (hc : ∀ q,0≤c q) (hv : ∀ q,0≤v q)
    (hSum : Summable c) (S : Finset ℕ) (hS : ∀ q,q∉S→v q=0) (z : ℝ) :
    (∑' q : ℕ,if z<(q:ℝ) then c q else 0)-
      (∑ q∈S.filter (fun q : ℕ=>z<(q:ℝ)),c q) ≤
        ∑' q,max 0 (c q-v q) := by
  let T := S.filter (fun q : ℕ=>z<(q:ℝ))
  let A (q : ℕ) := if q∈T then c q else 0
  let B (q : ℕ) := if z<(q:ℝ) ∧ q∉S then c q else 0
  let D (q : ℕ) := max 0 (c q-v q)
  have hA₀ (q : ℕ) (hq : q∉T) : A q=0 := if_neg hq
  have hAt : (∑' q,A q)=∑ q∈T,c q :=
    (tsum_eq_sum hA₀).trans (Finset.sum_congr rfl (fun q hq=>if_pos hq))
  have hA : Summable A := summable_of_ne_finset_zero hA₀
  have hB : Summable B := Summable.of_nonneg_of_le
    (fun q=>by unfold B; split <;> first | exact hc _ | exact le_rfl)
    (fun q=>by unfold B; split <;> first | exact hc _ | exact le_rfl) hSum
  have hD : Summable D := Summable.of_nonneg_of_le (fun _=>le_max_left _ _)
    (fun q=>max_le (hc q) (sub_le_self _ (hv q))) hSum
  have hAB (q : ℕ) : A q+B q=if z<(q:ℝ) then c q else 0 := by
    unfold A B T
    by_cases hZ : z<(q:ℝ) <;> by_cases hq : q∈S <;> simp [hZ,hq]
  have HH := hA.tsum_add hB
  simp only [hAB,hAt] at HH
  rw [HH,add_sub_cancel_left]
  apply hB.tsum_le_tsum _ hD
  intro q
  unfold B D
  split
  · rename_i h
    rw [hS q h.2,sub_zero,max_eq_right (hc q)]
  · exact le_max_left _ _

/-- The actual finite-tree support obstruction from §5 in fully
quantitative form. The missing upper estimate is not asserted. -/
theorem pratt_labels_actual_deficit_lower (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ, (∀ q,0≤c q) ∧ Summable c ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      ∃ K : ℝ,0<K ∧ ∀ (p : ℕ) (z : ℝ),p.Prime → 3≤z → 1≤Real.log z →
        1/Real.log z-K*(Real.log z)^(-(5/4):ℝ)-
            ((2/Real.log 2)*Real.log (p:ℝ))/(z*Real.log z)
          ≤ prattActualMissingMass c p := by
  obtain ⟨c,hC,_,hSum,hTc,_,HK⟩:=pratt_labels_sharp_tail_all_eps H
  obtain ⟨K,hK,hK'⟩:=HK (1/4) (by norm_num)
  obtain ⟨c',_,_,_,hTc',L,hL,HL⟩:=pratt_labels_large_tail_mass_main H
  have HId : c'=c := funext (fun q=>tendsto_nhds_unique (hTc' q) (hTc q))
  subst c'
  refine ⟨c,hC,hSum,hTc,K+L,by linarith,?_⟩
  intro p z hp hz hzL
  let S := (prattDownWords p).image (fun w=>w.getLastD p)
  let T := S.filter (fun q : ℕ=>z<(q:ℝ))
  let v := prattLabelRelativeOccurrence p
  have hz₀ : 0<z := by linarith
  have hLz : 0<Real.log z := by linarith
  have hv (q : ℕ) : 0≤v q := div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hv₀ (q : ℕ) (hq : q∉S) : v q=0 := by
    have H : prattOccurrences p q=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro w hw
      have HH := Finset.mem_filter.mp hw
      exact hq (Finset.mem_image.mpr ⟨w,HH.1,HH.2⟩)
    simp [v,prattLabelRelativeOccurrence,H]
  have hST : (T.card:ℝ)≤(2/Real.log 2)*Real.log (p:ℝ) := by
    have hcard : T.card≤vertices p :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        ((Finset.card_image_le).trans_eq (pratt_down_words_card p))
    exact (Nat.cast_le.mpr hcard).trans (pratt_label_vertices_log_upper p hp)
  have hSSize :
      (∑ q∈T,c q)≤((2/Real.log 2)*Real.log (p:ℝ))/(z*Real.log z)+
        K*(Real.log z)^(-(5/4):ℝ) := by
    let f (q : ℕ) := if z<(q:ℝ) then |c q-prattLabelRootModel q| else 0
    obtain ⟨hSummable,hE⟩:=hK' z hz
    have hE' : (∑' q,f q)≤K*(Real.log z)^(-(5/4):ℝ) := by
      simpa only [f,show (-(3/2:ℝ)+1/4)=-(5/4:ℝ) by norm_num] using hE
    have hQ (q : ℕ) (hq : q∈T) : prattLabelRootModel q≤1/(z*Real.log z) := by
      by_cases H : q.Prime
      · rw [prattLabelRootModel,if_pos H]
        have hR := (Finset.mem_filter.mp hq).2
        exact one_div_le_one_div_of_le (mul_pos hz₀ hLz)
          (mul_le_mul hR.le (Real.log_le_log hz₀ hR.le) hLz.le (by positivity))
      · rw [prattLabelRootModel,if_neg H]
        positivity
    calc
      _ ≤ ∑ q∈T,(1/(z*Real.log z)+f q) := by
        apply Finset.sum_le_sum
        intro q hq
        have H := (Finset.mem_filter.mp hq).2
        unfold f
        rw [if_pos H]
        linarith [le_abs_self (c q-prattLabelRootModel q),hQ q hq]
      _ = (T.card:ℝ)/(z*Real.log z)+∑ q∈T,f q := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one_div]
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hST (by positivity))
        ((hSummable.sum_le_tsum T (fun q _=>by split <;> first | exact abs_nonneg _ | exact le_rfl)).trans hE')
  have hTail := (abs_le.mp (HL z hz hzL)).1
  have hLow := pratt_infinite_deficit_lower c v hC hv hSum S hv₀ z
  change _≤∑' q,max 0 (c q-v q)
  change (∑' q : ℕ,if z<(q:ℝ) then c q else 0)-(∑ q∈T,c q)≤_ at hLow
  linarith [hLow,hTail,hSSize]

#print axioms pratt_labels_actual_deficit_lower
end
end Pratt
