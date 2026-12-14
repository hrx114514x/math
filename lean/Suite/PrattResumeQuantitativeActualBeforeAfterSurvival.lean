import Suite.PrattResumeQuantitativeActualListTestJoint
import Suite.PrattResumeQuantitativeActualCenteredBlocks
import Suite.PrattV40QuantitativeHit

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

/-- The additional loss after an earlier miss, on the same finite
virtual row. An integer-valued earlier count is only used through
the assertion that any positive earlier count is at least one. -/
theorem finite_before_after_hit_loss {Ω : Type*} (G : Finset Ω)
    (ρ A B : Ω → ℝ) (β C K : ℝ) (hβ : 0 ≤ β) (hK : 0 < K)
    (hρ : ∀ t∈G,0≤ρ t) (hA : ∀ t∈G,A t=0 ∨ 1≤A t)
    (hB : ∀ t∈G,0≤B t)
    (hm : β+C ≤ ∑ t∈G,ρ t*B t)
    (hc : (∑ t∈G,ρ t*A t*B t) ≤ C)
    (hsecond : (∑ t∈G,ρ t*(B t)^2) ≤ K) :
    let U := G.filter (fun t=>A t=0)
    let V := U.filter (fun t=>B t=0)
    (∑ t∈V,ρ t) ≤ (∑ t∈U,ρ t)-β^2/K := by
  classical
  intro U V
  have hUG : U ⊆ G := Finset.filter_subset _ _
  have hpart : (∑ t∈U,ρ t*B t)+(∑ t∈G.filter (fun t=>A t≠0),ρ t*B t) =
      ∑ t∈G,ρ t*B t := Finset.sum_filter_add_sum_filter_not G (fun t=>A t=0) _
  have hcost : (∑ t∈G.filter (fun t=>A t≠0),ρ t*B t) ≤ C := by
    apply le_trans _ hc
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro t ht
    by_cases h : A t=0
    · simp [h]
    · rw [if_pos h]
      have hx := (hA t ht).resolve_left h
      have hh := mul_le_mul_of_nonneg_right hx (mul_nonneg (hρ t ht) (hB t ht))
      nlinarith only [hh]
  have hβU : β ≤ ∑ t∈U,ρ t*B t := by linarith only [hm,hpart,hcost]
  have hsecU : (∑ t∈U,ρ t*(B t)^2) ≤ K :=
    (Finset.sum_le_sum_of_subset_of_nonneg hUG
      (fun t ht _=>mul_nonneg (hρ t ht) (sq_nonneg _))).trans hsecond
  have H := finite_hit_mass U ρ B β K hβ hK (fun t ht=>hρ t (hUG ht))
    (fun t ht=>hB t (hUG ht)) hβU hsecU
  have e : U.filter (fun t=>¬0<B t)=V := by
    ext t
    simp only [V,Finset.mem_filter,not_lt]
    exact and_congr_right (fun ht=>⟨fun hl=>le_antisymm hl (hB t (hUG ht)),fun he=>he.le⟩)
  have hp := Finset.sum_filter_add_sum_filter_not U (fun t=>0<B t) ρ
  rw [e] at hp
  linarith only [H,hp]

theorem actual_multi_before_after_survival {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime)
    (h2 : 2∈L) (m : ℕ) (b : Pratt.PrattFKLState P)
    (n eta : ℝ) (s : ℕ) (hn : 1<n) (heta : eta≤1/2)
    (hLdef : L=P.filter (fun p : ℕ=>(p:ℝ)≤Real.sqrt n))
    (F D : Finset (P×ℕ)) (hF : ∀ i∈F,n≤(i.1.val:ℝ) ∧ i.2≤m)
    (hD : ∀ i∈D,n≤(i.1.val:ℝ) ∧ i.2≤m)
    (β C K : ℝ) (hβ : 0≤β) (hK : 0<K) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun t=> (smoothHistoryWeight hL m c t).toReal
    let z := fun t (a : P×ℕ) =>
       natResidueHit a.1.val (normalizedFKLState b a.1) (sourceActualSolidOffset hL m c a.2 t)
    let A := fun t=>∑ i∈F,z t i
    let B := fun t=>∑ i∈D,z t i
    (β+C ≤ ∑ t∈G,ρ t*B t) →
    (∑ t∈G,ρ t*A t*B t) ≤ C →
    (∑ t∈G,ρ t*(B t)^2) ≤ K →
    (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
      then smoothHistoryWeight hP m b t else 0) ≤
       ENNReal.ofReal ((∑ t∈G.filter (fun t=>A t=0),ρ t)-β^2/K) := by
  classical
  intro c G ρ z A B hm hc hs
  let T := F.toList ++ D.toList
  have hT : ∀ a∈T,n≤(a.1.val:ℝ) ∧ a.2≤m := by
    intro i hi
    simp only [T,List.mem_append,Finset.mem_toList] at hi
    exact hi.elim (hF i) (hD i)
  let E := fun t (a : P×ℕ)=>sourceActualSolidOffset hL m c a.2 t ≡ normalizedFKLState b a.1 [MOD a.1.val]
  let Hit := G.filter (fun t=>∃ a∈T,E t a)
  let U := G.filter (fun t=>A t=0)
  let V := U.filter (fun t=>B t=0)
  have hzero (I : Finset (P×ℕ)) (t) : (∑ i∈I,z t i)=0 ↔ ∀ i∈I,¬E t i := by
    have hnz (i : P×ℕ) : 0≤z t i := by
      unfold z natResidueHit
      split <;> norm_num
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _=>hnz i)]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro h
    by_cases he : E t i <;> simp [E,z,natResidueHit] at he ⊢
  have hv : G.filter (fun t=>¬∃ a∈T,E t a) = V := by
    ext t
    simp only [Finset.mem_filter,V,U,T,List.mem_append,Finset.mem_toList,not_exists,not_and]
    change _ ↔ (t∈G ∧ (∑ i∈F,z t i)=0) ∧ (∑ i∈D,z t i)=0
    rw [hzero,hzero]
    aesop
  have hPos (t) (i) : 0≤z t i := by
    unfold z natResidueHit
    split <;> norm_num
  have hAp (t) : A t=0 ∨ 1≤A t := by
    by_cases he : ∃ i∈F,E t i
    · obtain ⟨i,hi,he⟩ := he
      have hz : z t i=1 := if_pos he
      right
      calc
        1 = z t i := hz.symm
        _ ≤ A t := Finset.single_le_sum (fun j _=>hPos t j) hi
    · left
      exact (hzero F t).mpr (fun i hi h=>he ⟨i,hi,h⟩)
  have hb := finite_before_after_hit_loss G ρ A B β C K hβ hK
      (fun _ _=>ENNReal.toReal_nonneg) (fun t _=>hAp t)
      (fun t _=>Finset.sum_nonneg (fun i _=>hPos t i)) hm hc hs
  have q := actual_multi_list_test_exact_gap hLP hP hL h2 m b n eta s hn heta hLdef T hT
  dsimp only at q
  change _ ≤ (∑ t∈G,smoothHistoryWeight hL m c t)-(∑ t∈Hit,smoothHistoryWeight hL m c t) at q
  have eq (I : Finset (SmoothHistory L hL m c)) :
      (∑ t∈I,smoothHistoryWeight hL m c t)=ENNReal.ofReal (∑ t∈I,ρ t) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [ENNReal.ofReal_toReal]
    rw [smoothHistoryWeight_eq_reciprocal]
    exact ENNReal.ofReal_ne_top
  rw [eq G,eq Hit,← ENNReal.ofReal_sub _ (Finset.sum_nonneg (fun _ _=>ENNReal.toReal_nonneg))] at q
  have hp := Finset.sum_filter_add_sum_filter_not G (fun t=>∃ a∈T,E t a) ρ
  rw [hv] at hp
  change (∑ t∈Hit,ρ t)+(∑ t∈V,ρ t) = _ at hp
  apply q.trans (ENNReal.ofReal_le_ofReal _)
  change _ ≤ (∑ t∈U,ρ t)-β^2/K
  change (∑ t∈V,ρ t) ≤ (∑ t∈U,ρ t)-β^2/K at hb
  linarith only [hp,hb]

/-- The literal before/after raw cross budget and remaining after mean. -/
theorem actual_multi_unmarked_before_after_budget {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime) (h2 : 2∈L)
    (m : ℕ) (b : Pratt.PrattFKLState P) (n eta : ℝ) (s : ℕ)
    (F D : Finset (P×ℕ)) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun t=> (smoothHistoryWeight hL m c t).toReal
    let C := sourceActualSolidOffset hL m c
    let x := normalizedFKLState b
    let u := fun a : P×ℕ => 1/(a.1.val:ℝ)
    let Z := fun (A : Finset (P×ℕ)) t =>
       ∑ a∈A,natResidueHit a.1.val (x a.1) (C a.2 t)
    (1/2 ≤ ∑ t∈G,ρ t) → (∑ a∈F,u a) ≤ 1/24 →
    (∀ a∈F∪D,
      letI : NeZero a.1.val := ⟨(hP _ a.1.property).ne_zero⟩
      (⟨x a.1,(normalizedFKLState_bounds hP b a.1).2⟩ : Fin a.1.val) ∉
       sourceSingleMarkDigits G a.1.val ρ (C a.2)) →
    (∀ a∈F,∀ d∈D,
      letI : NeZero a.1.val := ⟨(hP _ a.1.property).ne_zero⟩
      letI : NeZero d.1.val := ⟨(hP _ d.1.property).ne_zero⟩
      ((⟨x a.1,(normalizedFKLState_bounds hP b a.1).2⟩ : Fin a.1.val),
       (⟨x d.1,(normalizedFKLState_bounds hP b d.1).2⟩ : Fin d.1.val)) ∉
       sourcePairMarkDigits G a.1.val d.1.val ρ (C a.2) (C d.2)) →
    let U := ∑ a∈F,u a
    let V := ∑ a∈D,u a
    V/8+3*U*V ≤ (∑ t∈G,ρ t*Z D t) ∧
    (∑ t∈G,ρ t*Z F t*Z D t) ≤ 3*U*V := by
  intro c G ρ C x u Z hw hu hs hm U V
  let z := fun t (a : P×ℕ) => natResidueHit a.1.val (x a.1) (C a.2 t)
  let S := fun a : P×ℕ=>sourceResidueSingleMass G ρ (C a.2) a.1.val (x a.1)
  let J := fun a d : P×ℕ=>
      sourceFiniteJointMass G ρ (C a.2) (C d.2) a.1.val d.1.val (x a.1) (x d.1)
  let W := ∑ t∈G,ρ t
  have hW : W≤1 := actual_history_weight_real_subprobability hL m c G
  have nonneg (a) : 0≤u a := by unfold u; positivity
  have hsingle (a : P×ℕ) (ha : a∈F∪D) : |S a-W*u a|≤u a/4 := by
    letI : NeZero a.1.val := ⟨(hP _ a.1.property).ne_zero⟩
    exact source_single_good_mark_ledger G ρ (C a.2) a.1.val
      ⟨x a.1,(normalizedFKLState_bounds hP b a.1).2⟩ (hs a ha)
  have hfirst : (∑ t∈G,ρ t*Z D t)=∑ a∈D,S a := (residue_hit_moments G D ρ z).1
  constructor
  · rw [hfirst]
    have hlo : V/4≤∑ a∈D,S a := by
      unfold V
      rw [Finset.sum_div]
      exact Finset.sum_le_sum (fun a ha=>(good_residue_single_bounds _ _ _ (nonneg a)
        hw hW (hsingle a (Finset.mem_union_right _ ha))).1)
    have hv : 0≤V := Finset.sum_nonneg (fun a _=>nonneg a)
    have H := mul_le_mul_of_nonneg_right hu hv
    linarith only [hlo,H]
  · have he : (∑ t∈G,ρ t*Z F t*Z D t)=∑ a∈F,∑ d∈D,J a d := by
      unfold Z J sourceFiniteJointMass
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm (s := G) (t := D),Finset.sum_comm (s := F) (t := D)]
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    rw [he]
    calc
      _ ≤ ∑ a∈F,∑ d∈D,3*u a*u d := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro d hd
        letI : NeZero a.1.val := ⟨(hP _ a.1.property).ne_zero⟩
        letI : NeZero d.1.val := ⟨(hP _ d.1.property).ne_zero⟩
        apply good_residue_pair_bound _ _ _ (S a) (S d) (J a d) (nonneg a) (nonneg d) hW
          (hsingle a (Finset.mem_union_left _ ha)) (hsingle d (Finset.mem_union_right _ hd))
        exact source_pair_good_mark_ledger G ρ (C a.2) (C d.2) a.1.val d.1.val
          ⟨x a.1,(normalizedFKLState_bounds hP b a.1).2⟩
          ⟨x d.1,(normalizedFKLState_bounds hP b d.1).2⟩ (hm a ha d hd)
      _ = _ := by
        unfold U V
        simp only [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_comm

theorem actual_multi_unmarked_before_after_survival {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime) (h2 : 2∈L)
    (m : ℕ) (b : Pratt.PrattFKLState P) (n eta : ℝ) (s : ℕ)
    (hn : 1<n) (heta : eta≤1/2)
    (hLdef : L=P.filter (fun p : ℕ=>(p:ℝ)≤Real.sqrt n))
    (F D : Finset (P×ℕ)) (hF : ∀ i∈F,n≤(i.1.val:ℝ) ∧ i.2≤m)
    (hD : ∀ i∈D,n≤(i.1.val:ℝ) ∧ i.2≤m) (K : ℝ) (hK : 0<K) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun t=> (smoothHistoryWeight hL m c t).toReal
    let C := sourceActualSolidOffset hL m c
    let x := normalizedFKLState b
    let u := fun a : P×ℕ => 1/(a.1.val:ℝ)
    let Z := fun (A : Finset (P×ℕ)) t =>
       ∑ a∈A,natResidueHit a.1.val (x a.1) (C a.2 t)
    (1/2 ≤ ∑ t∈G,ρ t) → (∑ a∈F,u a) ≤ 1/24 →
    (∀ a∈F∪D,
      letI : NeZero a.1.val := ⟨(hP _ a.1.property).ne_zero⟩
      (⟨x a.1,(normalizedFKLState_bounds hP b a.1).2⟩ : Fin a.1.val) ∉
       sourceSingleMarkDigits G a.1.val ρ (C a.2)) →
    (∀ a∈F,∀ d∈D,
      letI : NeZero a.1.val := ⟨(hP _ a.1.property).ne_zero⟩
      letI : NeZero d.1.val := ⟨(hP _ d.1.property).ne_zero⟩
      ((⟨x a.1,(normalizedFKLState_bounds hP b a.1).2⟩ : Fin a.1.val),
       (⟨x d.1,(normalizedFKLState_bounds hP b d.1).2⟩ : Fin d.1.val)) ∉
       sourcePairMarkDigits G a.1.val d.1.val ρ (C a.2) (C d.2)) →
    let U := ∑ a∈F,u a
    let V := ∑ a∈D,u a
    (∑ t∈G,ρ t*(Z D t)^2) ≤ K →
    (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
      then smoothHistoryWeight hP m b t else 0) ≤
       ENNReal.ofReal ((∑ t∈G.filter (fun t=>Z F t=0),ρ t)-(V/8)^2/K) := by
  intro c G ρ C x u Z hw hu hs hm U V hSecond
  obtain ⟨hfirst,hcross⟩ :=
    actual_multi_unmarked_before_after_budget hLP hP hL h2 m b n eta s F D hw hu hs hm
  have hV : 0≤V := Finset.sum_nonneg (fun a _=>by unfold u; positivity)
  exact actual_multi_before_after_survival hLP hP hL h2 m b n eta s hn heta hLdef F D hF hD
    (V/8) (3*U*V) K (by positivity) hK hfirst hcross hSecond

#print axioms actual_multi_unmarked_before_after_survival

#print axioms actual_multi_unmarked_before_after_budget

#print axioms actual_multi_before_after_survival

#print axioms finite_before_after_hit_loss

end
end QuantitativePratt
