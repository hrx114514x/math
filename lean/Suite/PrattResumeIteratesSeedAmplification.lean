import Suite.PrattV14PrimeAmplification

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5000000

def prattSimultaneousFactorMiss {α : Type*} (S : Finset ℕ) (I : Finset α)
    (f : ℕ→ℕ) (Good : α→Finset ℕ) : Finset ℕ :=
  S.filter (fun n=>∃ i∈I,¬∃ p∈Good i,p∣f n)

/-- The simultaneous amplification has just ONE common low-factor
exception independent of the choices. The other term is the union over
choices, with the source factorial tail for each unsuccessful set.
The map f is n for integers, n−1 for sampled primes. -/
theorem pratt_simultaneous_factor_miss_bound {α : Type*}
    (S P : Finset ℕ) (I : Finset α) (f : ℕ→ℕ) (Good : α→Finset ℕ)
    (N k : ℕ) (C : ℝ) (hC : 0≤C)
    (hP : ∀ p∈P,p.Prime)
    (hf : ∀ n∈S,1≤f n ∧ f n≤N) (hInj : Set.InjOn f ↑S)
    (hGood : ∀ i∈I,Good i⊆P)
    (hRecip : ∀ i∈I,∑ p∈P \ Good i,1/(p:ℝ)≤C) :
    (prattSimultaneousFactorMiss S I f Good).card ≤
      (((S.filter (fun n=>(P.filter (fun p=>p∣f n)).card<k)).card:ℕ):ℝ)+
      (I.card:ℝ)*((N:ℝ)*C^k/(k.factorial:ℝ)) := by
  let Few := S.filter (fun n=>(P.filter (fun p=>p∣f n)).card<k)
  let B (i : α) := S.filter (fun n=>f n∈primeAmplificationBad (P \ Good i) N k)
  have hSub : prattSimultaneousFactorMiss S I f Good⊆Few∪I.biUnion B := by
    intro n hn
    obtain ⟨hS,i,hi,hnFail⟩ := Finset.mem_filter.mp hn
    by_cases hFew : (P.filter (fun p=>p∣f n)).card<k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS,hFew⟩)
    · apply Finset.mem_union_right _
      apply Finset.mem_biUnion.mpr
      refine ⟨i,hi,Finset.mem_filter.mpr ⟨hS,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hf n hS),?_⟩⟩⟩
      have hPN : P.filter (fun p=>p∣f n)⊆(P \ Good i).filter (fun p=>p∣f n) := by
        intro p hp
        obtain ⟨hpP,hDiv⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpP,fun H=>hnFail ⟨p,H,hDiv⟩⟩,hDiv⟩
      exact (le_of_not_gt hFew).trans (Finset.card_le_card hPN)
  have hOne (i : α) (hi : i∈I) :
      ((B i).card:ℝ)≤(N:ℝ)*C^k/(k.factorial:ℝ) := by
    have hBS : (B i).image f⊆primeAmplificationBad (P \ Good i) N k := by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_filter.mp hn).2
    have hInf : Set.InjOn f ↑(B i) := fun x hx y hy=>hInj
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
    have hh := Finset.card_le_card hBS
    rw [Finset.card_image_of_injOn hInf] at hh
    have H := primeAmplification_exact (P \ Good i) (fun p hp=>hP p (Finset.mem_sdiff.mp hp).1) N k
    apply (show ((B i).card:ℝ)≤_ by exact_mod_cast hh).trans (H.trans ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>by positivity)) (hRecip i hi) _
  have hU := (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))
  calc
    _ ≤ (Few.card:ℝ)+∑ i∈I,((B i).card:ℝ) := by exact_mod_cast hU
    _ ≤ (Few.card:ℝ)+∑ _i∈I,(N:ℝ)*C^k/(k.factorial:ℝ) :=
      add_le_add_left (Finset.sum_le_sum hOne) _
    _ = _ := by simp [nsmul_eq_mul,Few]

#print axioms pratt_simultaneous_factor_miss_bound
end
end Pratt
