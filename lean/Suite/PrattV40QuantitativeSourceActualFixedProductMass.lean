import Suite.PrattV40QuantitativeHistoryEntropy

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

/-- Literal fixed-product decoder bound on any finite event of actual
histories. This does not impose the extra prefix entropy premise M≥P. -/
theorem source_actual_smooth_fixed_product_mass {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (h2 : 2∈P) (T : Finset ℕ) (hT : T⊆P) (M : ℕ) (hM : 0<M)
    (n : ℕ) (b : Pratt.PrattFKLState P) (v : ℕ→ℕ) (W : Finset (SmoothHistory P hP n b))
    (hProd : ∀ t∈W,Pratt.wordMultiplier (smoothHistoryWord hP n b t)=M)
    (hTarget : ∀ t∈W,∀ p : P,p.val∈T→
      normalizedFKLState (smoothHistoryEndpoint hP n b t) p ≡ v p.val [MOD p.val]) :
    (∑ t∈W,smoothHistoryWeight hP n b t) ≤
      ENNReal.ofReal (((M:ℝ)/(∏ p∈T,p:ℕ)+1)*(supportRadical M:ℝ)/M) := by
  let X := W.image (smoothHistoryEncoding hP n b)
  have hW := normalized_trace_target_mass P T M (normalizedFKLState b) v X hP hT hM (by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨smoothHistory_normalizedTrace hP n b t,?_,normalizedFKLState_bounds hP _,?_,?_,hProd t ht,
      hTarget t ht⟩
    · change ((smoothHistoryStates hP n b t).map normalizedFKLState).head? = some (normalizedFKLState b)
      simp [List.head?_map,smoothHistoryStates_head]
    · intro z hz p
      obtain ⟨b',_,rfl⟩:=List.mem_map.mp hz
      intro hd
      obtain ⟨hp,hl⟩ := normalizedFKLState_bounds hP b' p
      exact (not_le_of_gt hl) (Nat.le_of_dvd hp hd)
    · intro m hm
      exact ⟨smoothHistoryWord_all_ge_two hP h2 n b t m hm,smoothHistoryWord_prime_support hP n b t m hm⟩)
  have hi := smoothHistoryEncoding_injective hP n b
  rw [show X=W.image (smoothHistoryEncoding hP n b) from rfl,
    Finset.sum_image (fun _ _ _ _ e=>hi e)] at hW
  have hEq : (∑ t∈W,smoothHistoryWeight hP n b t) = ENNReal.ofReal (∑ _∈W,(1:ℝ)/M) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [smoothHistoryWeight_eq_reciprocal,hProd t ht]
  have hRad : ((endpointMultiplicity P M):ℝ)≤supportRadical M :=
    by exact_mod_cast endpointMultiplicity_le_supportRadical P (fun p=>hP p.val p.property) M hM.ne'
  rw [hEq]
  apply ENNReal.ofReal_le_ofReal
  refine hW.trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRad (by positivity)) (by positivity)

theorem source_actual_smooth_fixed_word_mass {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (n : ℕ) (b : Pratt.PrattFKLState P) (w : List ℕ)
    (hM : 0<Pratt.wordMultiplier w) (W : Finset (SmoothHistory P hP n b))
    (hWord : ∀ t∈W,smoothHistoryWord hP n b t=w) :
    (∑ t∈W,smoothHistoryWeight hP n b t) ≤
      ENNReal.ofReal ((supportRadical (Pratt.wordMultiplier w):ℝ)/(Pratt.wordMultiplier w:ℝ)) := by
  let e (t : SmoothHistory P hP n b) := (smoothHistoryEncoding hP n b t).2
  have hI : Set.InjOn e (↑W : Set (SmoothHistory P hP n b)) := by
    intro t ht u hu H
    apply smoothHistoryEncoding_injective hP n b
    apply Prod.ext (show smoothHistoryWord hP n b t=smoothHistoryWord hP n b u from
      (hWord t ht).trans (hWord u hu).symm) H
  have hW := normalized_trace_fixed_word_mass P w (normalizedFKLState b) (W.image e)
    (fun p=>hP p.val p.property) hM (by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    have ht' := smoothHistory_normalizedTrace hP n b t
    rw [hWord t ht] at ht'
    refine ⟨ht',?_,normalizedFKLState_bounds hP _⟩
    change ((smoothHistoryStates hP n b t).map normalizedFKLState).head? = some (normalizedFKLState b)
    simp [List.head?_map,smoothHistoryStates_head])
  rw [Finset.sum_image (fun t ht u hu H=>hI ht hu H)] at hW
  have hEq : (∑ t∈W,smoothHistoryWeight hP n b t) =
      ENNReal.ofReal (∑ _∈W,(1:ℝ)/Pratt.wordMultiplier w) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [smoothHistoryWeight_eq_reciprocal,hWord t ht]
  rw [hEq]
  apply ENNReal.ofReal_le_ofReal
  refine hW.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast endpointMultiplicity_le_supportRadical P (fun p=>hP p.val p.property) (Pratt.wordMultiplier w) hM.ne'

theorem source_smooth_history_residueWord {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (h2 : 2∈P)
    (n : ℕ) (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP n b) :
    Pratt.ResidueWord (·∈P) (encodeFiniteState (normalizedFKLState b))
      (smoothHistoryWord hP n b t) (encodeFiniteState (normalizedFKLState (smoothHistoryEndpoint hP n b t))) := by
  apply normalized_trace_is_residue_word (s:=((smoothHistoryStates hP n b t).map normalizedFKLState))
  · exact smoothHistory_normalizedTrace hP n b t
  · simp [List.head?_map,smoothHistoryStates_head]
  · intro z hz p
    obtain ⟨b',_,rfl⟩:=List.mem_map.mp hz
    intro hd
    obtain ⟨hp,hl⟩ := normalizedFKLState_bounds hP b' p
    exact (not_le_of_gt hl) (Nat.le_of_dvd hp hd)
  · intro m hm
    exact ⟨smoothHistoryWord_all_ge_two hP h2 n b t m hm,smoothHistoryWord_prime_support hP n b t m hm⟩

theorem source_actual_smooth_word_decode {P : Finset ℕ} (hP : ∀ p∈P,p.Prime) (h2 : 2∈P)
    (n k : ℕ) (b : Pratt.PrattFKLState P)
    (t : SmoothHistory P hP n b) (u : SmoothHistory P hP k b)
    (hProd : Pratt.wordMultiplier (smoothHistoryWord hP n b t)=Pratt.wordMultiplier (smoothHistoryWord hP k b u))
    (hOff : Pratt.wordOffset (smoothHistoryWord hP n b t)=Pratt.wordOffset (smoothHistoryWord hP k b u)) :
    smoothHistoryWord hP n b t=smoothHistoryWord hP k b u :=
  Pratt.residueWord_decode (source_smooth_history_residueWord hP h2 n b t)
    (source_smooth_history_residueWord hP h2 k b u) hProd hOff

#print axioms source_actual_smooth_word_decode
#print axioms source_actual_smooth_fixed_product_mass
#print axioms source_actual_smooth_fixed_word_mass
end
end QuantitativePratt
