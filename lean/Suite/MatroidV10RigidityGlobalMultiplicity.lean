import Suite.MatroidV10RigidityExceptionMultiplicity

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C A : Type} [Fintype E] [Fintype C] [Fintype A] [DecidableEq E]

/-- The local missing-color cost charges each color incidence once.
    The first exceptional incidence is subtracted only after borrowing the
    mass of nonsimple labels from the upper bound on all good-group mass. -/
theorem rigidity_missing_colors_pay_multiplicity
    (x : E → ℝ) (hx : ∀ e, 0≤x e) (P : Finset E)
    (Aset : A → Finset E)
    (hDis : Set.PairwiseDisjoint (Set.univ : Set A) Aset)
    (exception : C → E → Prop) [∀ c, DecidablePred (exception c)] (ex : E → ℝ)
    (hEx : ∀ e, ex e = ∑ c : C, if exception c e then (1:ℝ) else 0)
    (hP : ∀ e, e∉P → 1 ≤ ex e) (hP0 : ∀ e∈P, ex e=0)
    (complete : A → C → Prop) [DecidablePred (fun u : A × C => ¬complete u.1 u.2)] (δ : ℝ) (hδ : 0≤δ) (hδ₁ : δ<1)
    (hMiss : ∀ i c, ¬complete i c → 1-δ ≤ rankLoad x ((Aset i).filter (exception c)))
    (U : Finset E) (hU : U=(Finset.univ : Finset A).biUnion Aset)
    (Y : ℝ) (hY : ∑ e : E, ex e*x e ≤ Y)
    :
    ((Fintype.card {u : A × C // ¬complete u.1 u.2} : ℕ) : ℝ)*(1-δ) ≤
      Y-rankLoad x (Finset.univ \ P)+rankLoad x (U \ P) := by
  classical
  let M := (Finset.univ : Finset (A × C)).filter (fun u => ¬complete u.1 u.2)
  let a (e : E) := if e∈P then 0 else x e
  have h0 (e : E) : 0 ≤ ex e*x e-a e := by
    by_cases he : e∈P
    · simp [a,he,hP0 e he]
    · have h := mul_le_mul_of_nonneg_right (hP e he) (hx e)
      simp [a,he] at *
      linarith only [h]
  have hC : Fintype.card {u : A × C // ¬complete u.1 u.2}=M.card := by
    simp [M,Fintype.card_subtype]
  rw [hC]
  have hB : (M.card:ℝ)*(1-δ) ≤ ∑ u ∈ M,rankLoad x ((Aset u.1).filter (exception u.2)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum (fun u hu => hMiss u.1 u.2 (Finset.mem_filter.mp hu).2)
  have hTotal : (∑ u : A × C,rankLoad x ((Aset u.1).filter (exception u.2))) =
        ∑ e ∈ U,ex e*x e := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    have hh (c : C) : (∑ i : A,rankLoad x ((Aset i).filter (exception c))) =
        ∑ e ∈ U, if exception c e then x e else 0 := by
      simp only [rankLoad,Finset.sum_filter]
      rw [hU,Finset.sum_biUnion (fun i _ j _ h => hDis (Set.mem_univ i) (Set.mem_univ j) h)]
    simp_rw [hh]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [hEx,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : exception c e <;> simp [h]
  have hB' := hB.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M)
    (fun u _ _ => Finset.sum_nonneg (fun e _ => hx e)))
  rw [hTotal] at hB'
  have hSum (F : Finset E) : (∑ e ∈ F,a e)=rankLoad x (F\P) := by
    simp only [rankLoad,Finset.sdiff_eq_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e∈P <;> simp [a,h]
  have hInc := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun e _ _ => h0 e)
  simp only [Finset.sum_sub_distrib,hSum] at hInc
  linarith only [hB',hInc,hY]

#print axioms rigidity_missing_colors_pay_multiplicity
end
end MatroidBounds
