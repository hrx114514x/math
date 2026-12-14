import Suite.FKSSamplingPlaneSampleEvents
import Suite.FKSSamplingPlaneRestoration

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem plane_available_insert_matching (ed : E→Finset V) (m : Finset E) (j : E)
    (hm : Matching ed m) (ha : planeLineAvailable ed m j) :
    Matching ed (insert j m) := by
  intro e he f hf hn
  by_cases hE : e=j
  · subst e
    exact ha f ((Finset.mem_insert.mp hf).resolve_left (Ne.symm hn))
  · have heM := (Finset.mem_insert.mp he).resolve_left hE
    by_cases hF : f=j
    · subst f
      exact (ha e heM).symm
    · exact hm e heM f ((Finset.mem_insert.mp hf).resolve_left hF) hn

/-- Assemble an actual finite law from an outside-matching law and a
    subprobability of choosing one available plane line per sample. -/
theorem plane_restore_assemble_law (ed : E→Finset V) (S : Finset E)
    (p : Finset E→ℝ) (hp : Law ed p)
    (hout : ∀ m,0<p m→Disjoint m S)
    (q : Finset E→↥S→ℝ) (hq : ∀ m j,0≤q m j) (hq1 : ∀ m,(∑ j,q m j)≤1)
    (hfit : ∀ m j,0<p m→0<q m j→planeLineAvailable ed m j.val)
    (d : ↥S→ℝ) (hd : ∀ j,(∑ m,p m*q m j)=d j) :
    ∃ r, Law ed r ∧ (∀ f, f∉S → marginal r f=marginal p f) ∧
      ∀ j : ↥S,marginal r j.val=d j := by
  classical
  let C := Option ↥S
  let q₁ (m : Finset E) (o : C) : ℝ :=
    o.elim (1-∑ j,q m j) (q m)
  let s (i : Finset E × C) : Finset E :=
    i.2.elim i.1 (fun j => insert j.val i.1)
  let w (i : Finset E × C) : ℝ := p i.1*q₁ i.1 i.2
  have hq₁ (m : Finset E) (o : C) : 0≤q₁ m o := by
    cases o with
    | none => exact sub_nonneg.mpr (hq1 m)
    | some j => exact hq m j
  have hqTotal (m : Finset E) : (∑ o : C,q₁ m o)=1 := by
    rw [Fintype.sum_option]
    change (1-∑ j,q m j)+(∑ j,q m j)=1
    ring
  have hw (i : Finset E × C) : 0≤w i := mul_nonneg (hp.1 _) (hq₁ _ _)
  have hw1 : (∑ i,w i)=1 := by
    rw [Fintype.sum_prod_type]
    simp only [w,← Finset.mul_sum,hqTotal,mul_one,hp.2.1]
  have hM (i : Finset E × C) (h : 0<w i) : Matching ed (s i) := by
    have hp' : 0<p i.1 := by
      by_contra! H
      exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg H (hq₁ _ _)) h
    have hq' : 0<q₁ i.1 i.2 := by
      by_contra! H
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hp.1 _) H) h
    cases ho : i.2 with
    | none => simpa [s,ho] using hp.2.2 i.1 hp'
    | some j =>
      have hQ : 0<q i.1 j := by simpa [q₁,ho] using hq'
      simpa [s,ho] using plane_available_insert_matching ed i.1 j.val
        (hp.2.2 i.1 hp') (hfit i.1 j hp' hQ)
  let r := pushWeights s w
  refine ⟨r,pushWeights_law ed s w hw hw1 hM,?_,?_⟩
  · intro f hf
    rw [pushWeights_marginal,Fintype.sum_prod_type]
    unfold marginal
    apply Finset.sum_congr rfl
    intro m _
    have hMem (o : C) : f∈s (m,o) ↔ f∈m := by
      cases o with
      | none => rfl
      | some j =>
        change f∈insert j.val m ↔ f∈m
        have H : f≠j.val := fun H => hf (H.symm ▸ j.property)
        simp [H]
    simp_rw [hMem,w]
    by_cases H : f∈m
    · simp only [if_pos H,← Finset.mul_sum,hqTotal,mul_one]
    · simp [H]
  · intro j
    rw [pushWeights_marginal,Fintype.sum_prod_type,← hd j]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hz : p m=0
    · simp [w,hz]
    have hp' : 0<p m := lt_of_le_of_ne (hp.1 m) (Ne.symm hz)
    have hNM : j.val∉m := fun he => (Finset.disjoint_left.mp (hout m hp')) he j.property
    rw [Fintype.sum_option]
    change (if j.val∈m then p m*q₁ m none else 0)+
      (∑ k : ↥S,if j.val∈insert k.val m then p m*q₁ m (some k) else 0)=p m*q m j
    have hEq (k : ↥S) : j.val∈insert k.val m ↔ j=k := by
      simp [hNM,Subtype.ext_iff]
    simp only [hNM,if_false,zero_add,hEq,q₁,Option.elim_some]
    simp [Finset.sum_ite_eq,Finset.sum_ite_eq']

#print axioms plane_restore_assemble_law
end
end FKS
