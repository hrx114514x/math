import Suite.PrattV40QuantitativeObservationPushforward
import Suite.PrattV40QuantitativeLiteralContinuationProfiles
import Suite.PrattV40QuantitativeSieveScales
import Suite.PrattV40QuantitativePrefixEntropy

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

theorem word_product_ge_two_pow_length {w : List ℕ} (hw : ∀ m ∈ w, 2 ≤ m) :
    2^w.length ≤ Pratt.wordMultiplier w := by
  induction w with
  | nil => decide
  | cons m w ih =>
    simp only [List.length_cons,Pratt.wordMultiplier_cons,pow_succ']
    exact Nat.mul_le_mul (hw m (List.mem_cons_self ..))
      (ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)))

set_option maxHeartbeats 800000 in
/-- Product cardinality, multiplicity, and first-time sieve length for
the actual qualifying process at the manuscript scale. -/
theorem actual_light_two_time_record_profile (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℝ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) m k b
      (G : Finset (SmoothHistory P hP (m+k) b)) (j : ℕ) (hj : j ≤ k),
      (∀ x ∈ G, SourceLightBudget hP (m+k) b n ((Real.log n)^2) (eta*Real.log n) x) →
      10*Real.log n ≤ j →
      let g := actualTwoTimeRecord hP m k b j
      let U := G.image (fun t => (g t).1)
      (U.card:ℝ) ≤ Real.exp (2*eps*Real.log n) ∧
      ∀ v ∈ U, 0 < v.1 ∧ 0 < v.2 ∧ 2*(2*n)^6 ≤ v.1 ∧
        (endpointMultiplicity P v.1:ℝ)*endpointMultiplicity P v.2 ≤ Real.exp (2*eps*Real.log n) := by
  filter_upwards [eventually_ge_atTop ((2:ℝ)^14),
    actual_light_continuation_subproduct_profiles eta eps heta] with n hn hp
  intro P hP h2 m k b G j hj hG hs g U
  let V := (U.image Prod.fst) ∪ (U.image Prod.snd)
  have H := hp P hP h2 (m+k) b V (by
    intro M hM
    rcases Finset.mem_union.mp hM with hl | hl
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      let w := (smoothHistoryWord hP (m+k) b x).take k
      exact ⟨x,w.take j,hG x hx,(List.take_sublist _ _).trans (List.take_sublist _ _),rfl⟩
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      let w := (smoothHistoryWord hP (m+k) b x).take k
      exact ⟨x,w.drop j,hG x hx,(List.drop_sublist _ _).trans (List.take_sublist _ _),rfl⟩)
  have hEq : Real.exp (2*eps*Real.log n) = Real.exp (eps*Real.log n)*Real.exp (eps*Real.log n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · have he : U ⊆ V.product V := by
      intro v hv
      exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩
    have hc := Finset.card_le_card he
    have hc' := hc.trans_eq (Finset.card_product V V)
    rw [hEq]
    exact (by exact_mod_cast hc' : (U.card:ℝ) ≤ (V.card:ℝ)*(V.card:ℝ)).trans
      (mul_le_mul H.1 H.1 (by positivity) (by positivity))
  · intro v hv
    have hV1 := H.2 v.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))
    have hV2 := H.2 v.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    let w := (smoothHistoryWord hP (m+k) b x).take k
    have hw (a : ℕ) (ha : a ∈ w) : 2 ≤ a :=
      smoothHistoryWord_all_ge_two hP h2 (m+k) b x a ((List.take_sublist _ _).subset ha)
    have hA (a : ℕ) (ha : a ∈ w.take j) : 2 ≤ a := hw a ((List.take_sublist _ _).subset ha)
    have hD (a : ℕ) (ha : a ∈ w.drop j) : 2 ≤ a := hw a ((List.drop_sublist _ _).subset ha)
    have h1 := positive_wordMultiplier (fun a ha => (by decide : 0 < 2).trans_le (hA a ha))
    have h2' := positive_wordMultiplier (fun a ha => (by decide : 0 < 2).trans_le (hD a ha))
    have hl : (w.take j).length = j := by
      simp [w,List.length_take,smoothHistoryWord_length,min_eq_left hj,
        show k ≤ m+k by omega]
    have hprod := word_product_ge_two_pow_length hA
    rw [hl] at hprod
    refine ⟨h1,h2',original_prefix_geom_scale n j _ hn hs hprod,?_⟩
    rw [hEq]
    have c1 : (endpointMultiplicity P (Pratt.wordMultiplier (w.take j)):ℝ) ≤
        supportRadical (Pratt.wordMultiplier (w.take j)) := by
      exact_mod_cast (endpointMultiplicity_le_supportRadical P
        (fun p => hP p.val p.property) _ h1.ne')
    have c2 : (endpointMultiplicity P (Pratt.wordMultiplier (w.drop j)):ℝ) ≤
        supportRadical (Pratt.wordMultiplier (w.drop j)) := by
      exact_mod_cast (endpointMultiplicity_le_supportRadical P
        (fun p => hP p.val p.property) _ h2'.ne')
    exact mul_le_mul (c1.trans hV1) (c2.trans hV2) (by positivity) (by positivity)

#print axioms actual_light_two_time_record_profile
end
end QuantitativePratt
