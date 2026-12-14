import Suite.MatroidV10RyserExtreme

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- A normalized positive optimal support of d² edges is uniformly
    weighted. Every point on it is tight and any two distinct positive
    edges intersect in exactly one point. -/
theorem rigidity_uniform_support_structure
    (edge : E → Finset V) (x : E → ℝ) (d : ℕ) (hd : 2 ≤ d)
    (hk : ∀ e, (edge e).card=d+1)
    (hInter : ∀ e f, ∃ v, v∈edge e ∧ v∈edge f)
    (hpos : ∀ e, 0 < x e)
    (hFeas : ∀ v, rankLoad x (FKS.vertexRow edge v) ≤ 1)
    (hWeight : (∑ e : E,x e) = d)
    (hCount : Fintype.card E = d*d) :
    (∀ e, x e=1/(d:ℝ)) ∧
      (∀ e v, v∈edge e → rankLoad x (FKS.vertexRow edge v)=1) ∧
      (∀ e f, e≠f → ((edge e)∩(edge f)).card=1) := by
  classical
  have hdReal : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hdPos : 0 < (d:ℝ) := by linarith
  have hCap (e : E) : x e ≤ 1/(d:ℝ) := by
    have h := intersecting_weight_cap edge x (fun e => (hpos e).le) hFeas hInter e
    simp only [hk,hWeight,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
    apply (le_div_iff₀ hdPos).2
    linarith
  have hUniform (e : E) : x e = 1/(d:ℝ) := by
    apply le_antisymm (hCap e)
    apply le_of_not_gt
    intro h
    have hc := Finset.sum_lt_sum (fun (e : E) (_ : e ∈ Finset.univ) => hCap e)
      ⟨e,Finset.mem_univ _,h⟩
    rw [hWeight,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hCount,Nat.cast_mul] at hc
    have hcR : (d:ℝ)*d*(1/(d:ℝ)) = d := by field_simp
    rw [hcR] at hc
    exact lt_irrefl _ hc
  let multiplicity (e f : E) := ((edge e).filter (fun v => v∈edge f)).card
  have hDouble (e : E) : (∑ v ∈ edge e,rankLoad x (FKS.vertexRow edge v)) =
      ∑ f : E, (multiplicity e f : ℝ)*x f := by
    simp only [rankLoad,FKS.vertexRow,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hMult (e f : E) : 1 ≤ multiplicity e f :=
    Finset.card_pos.mpr ((hInter e f).imp (fun v h => Finset.mem_filter.mpr h))
  have hSame (e : E) : multiplicity e e=d+1 := by
    unfold multiplicity
    rw [Finset.filter_eq_self.mpr (fun _ h => h),hk]
  have hBase (e : E) : (∑ f : E, if f=e then ((d:ℝ)+1)*x f else x f) = (d:ℝ)+1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    have hErase : (∑ f ∈ Finset.univ.erase e, if f=e then ((d:ℝ)+1)*x f else x f) =
        ∑ f ∈ Finset.univ.erase e, x f :=
      Finset.sum_congr rfl (fun f hf => if_neg (Finset.mem_erase.mp hf).1)
    rw [hErase,if_pos rfl]
    have hTot := Finset.sum_erase_add (Finset.univ : Finset E) x (Finset.mem_univ e)
    rw [hWeight] at hTot
    have hProd : (d:ℝ)*x e = 1 := by rw [hUniform e]; field_simp
    nlinarith only [hTot,hProd]
  have hCompared (e f : E) : (if f=e then ((d:ℝ)+1)*x f else x f) ≤
      (multiplicity e f : ℝ)*x f := by
    by_cases h : f=e
    · subst f
      simp [hSame]
    · rw [if_neg h]
      have hM : (1:ℝ) ≤ multiplicity e f := by exact_mod_cast hMult e f
      simpa using mul_le_mul_of_nonneg_right hM (hpos f).le
  have hLower (e : E) : (d:ℝ)+1 ≤ ∑ v ∈ edge e,rankLoad x (FKS.vertexRow edge v) := by
    rw [← hBase e,hDouble]
    exact Finset.sum_le_sum (fun f _ => hCompared e f)
  have hUpper (e : E) : (∑ v ∈ edge e,rankLoad x (FKS.vertexRow edge v)) ≤ (d:ℝ)+1 := by
    simpa [hk] using Finset.sum_le_sum (s := edge e) (fun v _ => hFeas v)
  refine ⟨hUniform,?_,?_⟩
  · intro e v hv
    apply le_antisymm (hFeas v)
    apply le_of_not_gt
    intro h
    have hc := Finset.sum_lt_sum (fun w (_ : w ∈ edge e) => hFeas w) ⟨v,hv,h⟩
    simp [hk] at hc
    exact (not_lt_of_ge (hLower e)) hc
  · intro e f hef
    have hh : multiplicity e f ≤ 1 := by
      apply le_of_not_gt
      intro h
      have hM : (1:ℝ) < multiplicity e f := by exact_mod_cast h
      have hc : (if f=e then ((d:ℝ)+1)*x f else x f) < (multiplicity e f : ℝ)*x f := by
        rw [if_neg (Ne.symm hef)]
        simpa using mul_lt_mul_of_pos_right hM (hpos f)
      have hs := Finset.sum_lt_sum (fun w (_ : w ∈ Finset.univ) => hCompared e w)
        ⟨f,Finset.mem_univ _,hc⟩
      rw [hBase,← hDouble] at hs
      exact (not_lt_of_ge (hUpper e)) hs
    have heq : (edge e).filter (fun v => v∈edge f) = (edge e)∩(edge f) := by ext v; simp
    exact heq ▸ Nat.le_antisymm hh (hMult e f)

#print axioms rigidity_uniform_support_structure
end
end MatroidBounds
