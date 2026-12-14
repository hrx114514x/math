import Suite.PrattResumeHeightGoodEndpointSet

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def prattExceptionalTop (M : ℕ) (E : Finset ℕ) (G : ℕ→Prop) : Finset ℕ := by
  classical
  exact E ∪ E.biUnion (fun q => (Finset.Icc 1 M).biUnion (fun m =>
    if G (m*q+1) then prattFiniteGoodPrimeEndpoints M (m*q+1) G else ∅))

def prattDeepGoodTop (Y J M : ℕ) (G : ℕ→Prop) : Finset ℕ := by
  classical
  exact ((Finset.Icc Y M).filter G).biUnion (fun q =>
    ((prattFiniteGoodPrimeWords M q G).filter (fun w=>J≤w.length)).image (readPrimePath q))

theorem pratt_actual_exceptional_top_weight (σ M : ℕ) (E : Finset ℕ) (G : ℕ→Prop)
    (t : ℝ) (ht : 1≤t) (hM : 2≤M) (hE : ∀ q∈E,1<q)
    (hG : ∀ q,G q → q.Prime ∧ q≤M)
    (hRow : ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,prattGoodPath G q w) →
      ∑ w∈W,prattTiltedWord σ t q w≤2*Real.sqrt (Real.log (q:ℝ))) :
    ∑ p∈prattExceptionalTop M E G,prattLogWeight σ p≤
      (1+2*(Real.log (M:ℝ))^(1/2:ℝ)*(1+Real.log (M:ℝ)))*
      (∑ q∈E,prattLogWeight σ q) := by
  classical
  let B := 2*(Real.log (M:ℝ))^(1/2:ℝ)
  let T (q m : ℕ) := if G (m*q+1) then prattFiniteGoodPrimeEndpoints M (m*q+1) G else ∅
  have hB : 0≤B := by dsimp [B]; positivity
  apply pratt_last_exception_transfer σ M E (fun _=>Finset.Icc 1 M) T B hE
    (fun _ _ _ hm=>Finset.mem_Icc.mp hm) hB
  intro q hq m hm
  by_cases h : G (m*q+1)
  · exact (by simpa [T,h,B] using (pratt_finite_good_endpoints_mass σ M (m*q+1) G t ht
        (hG _ h).1.one_lt (hG _ h).2 (hRow _ h)))
  · simpa [T,h] using mul_nonneg hB (pratt_log_tilted_mass_nonneg σ (m*q+1))

theorem pratt_actual_deep_good_top_weight (σ Y J M : ℕ) (G : ℕ→Prop)
    (t : ℝ) (ht : 1≤t) (hM : 2≤M) (hY : 4≤Y)
    (hG : ∀ q,G q → q.Prime ∧ q≤M)
    (hRow : ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,prattGoodPath G q w) →
      ∑ w∈W,prattTiltedWord σ t q w≤2*Real.sqrt (Real.log (q:ℝ))) :
    ∑ p∈prattDeepGoodTop Y J M G,prattLogWeight σ p≤
      2*(Real.log (M:ℝ))^(1/2:ℝ)*(1+Real.log (M:ℝ))/t^J := by
  classical
  let R := (Finset.Icc Y M).filter G
  let S (q : ℕ) := prattFiniteGoodPrimeWords M q G
  refine pratt_deep_good_endpoint_mass σ M t J R (prattDeepGoodTop Y J M G) S
    readPrimePath ht hM ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqr,hrM⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact ⟨hY.trans hqr,hrM⟩
  · intro q _ u hu
    exact (hG _ (pratt_good_path_end (Finset.mem_filter.mp hu).2)).1.two_le
  · intro p hp
    obtain ⟨q,hq,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hu,hJ⟩ := Finset.mem_filter.mp hu
    exact ⟨q,hq,u,hu,hJ,rfl⟩
  · intro q hq
    have hh := hRow q (Finset.mem_filter.mp hq).2 (S q)
      (fun _ hu=>(Finset.mem_filter.mp hu).2)
    simpa [prattTiltedWord, Real.sqrt_eq_rpow] using hh

#print axioms pratt_actual_exceptional_top_weight
#print axioms pratt_actual_deep_good_top_weight
end
end Pratt
