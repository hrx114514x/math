import Suite.MatroidV22PrivateChooseCompatible

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]

/-- A label in a near-saturated clique can have at most two own
light slots, and its extra clipping cost to other groups is the
sum of its old deficits, these two unit charges, and its actual previous loss. -/
theorem private_label_second_clip_from_slack
    (slot : C → V) (Own : Finset V) (p x : V → ℝ)
    (hp : ∀ v,p v≤1) (hLight : ∀ c,slot c∉Own → p (slot c)≤1/2)
    (hOwn : ∀ c,slot c∈Own → x (slot c)≤p (slot c))
    (hSlack : (∑ c : C,(1-p (slot c)))≤101/100)
    (k : ℝ)
    (hLoss : (∑ c∈Finset.univ.filter (fun c => slot c∈Own),(p (slot c)-x (slot c)))≤k/20) :
    ((Finset.univ : Finset C).filter (fun c => slot c∉Own)).card≤2 ∧
      (∑ c : C, if slot c∈Own then (1-x (slot c)) else 1)≤101/100+2+k/20 := by
  classical
  let Light := (Finset.univ : Finset C).filter (fun c => slot c∉Own)
  have hC : (Light.card:ℝ)/2≤101/100 := by
    calc
      _ = ∑ c∈Light,(1/2:ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ c∈Light,(1-p (slot c)) := by
        apply Finset.sum_le_sum
        intro c hc
        have h := hLight c (Finset.mem_filter.mp hc).2
        linarith
      _ ≤ ∑ c : C,(1-p (slot c)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => sub_nonneg.mpr (hp _))
      _ ≤ _ := hSlack
  have hCard : Light.card≤2 := by
    by_contra! h
    have hc : (3:ℝ)≤Light.card := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  refine ⟨hCard,?_⟩
  have hTerm (c : C) :
      (if slot c∈Own then (1-x (slot c)) else 1)≤
        (1-p (slot c))+(if slot c∉Own then 1 else 0)+
        (if slot c∈Own then p (slot c)-x (slot c) else 0) := by
    by_cases h : slot c∈Own <;> simp [h]
    linarith only [hp (slot c)]
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => hTerm c)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hSum
  rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hSum
  change (∑ c : C, if slot c∈Own then (1-x (slot c)) else 1)≤
    (∑ c : C,(1-p (slot c)))+(Light.card:ℝ)+
        (∑ c∈Finset.univ.filter (fun c => slot c∈Own),(p (slot c)-x (slot c))) at hSum
  have hCard' : (Light.card:ℝ)≤2 := by exact_mod_cast hCard
  linarith only [hSum,hCard',hSlack,hLoss]

#print axioms private_label_second_clip_from_slack
end
end MatroidBounds
