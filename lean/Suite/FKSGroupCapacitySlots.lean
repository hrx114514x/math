import Suite.FKSGroupCapacityPacking

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E]

def placedSlotLoad (x : E → ℝ) (T : Finset E) {r : ℕ}
    (place : ↥T → Fin r) (j : Fin r) : ℝ :=
  ∑ e : ↥T, if place e=j then x e.1 else 0

theorem unitPacking_into_slots (x : E → ℝ) (T : Finset E) (r : ℕ)
    (label : E→E) (hu : UnitPacking T x label) (hcount : (T.image label).card≤r) :
    ∃ place : ↥T → Fin r, ∀ j, placedSlotLoad x T place j≤1 := by
  classical
  let B := T.image label
  let code := Fintype.equivFin ↥B
  have hR : Fintype.card ↥B ≤ r := by simpa [B] using hcount
  let embed (b : ↥B) : Fin r := (code b).castLE hR
  have hI : Function.Injective embed := by
    intro a b H
    apply code.injective
    exact Fin.ext (congrArg (fun z : Fin r => z.1) H)
  let place (e : ↥T) := embed ⟨label e.1,Finset.mem_image_of_mem _ e.2⟩
  refine ⟨place,fun j => ?_⟩
  by_cases H : ∃ e : ↥T, place e=j
  · obtain ⟨e,he⟩ := H
    have H' (f : ↥T) : place f=j ↔ label f.1=label e.1 := by
      rw [← he]
      constructor
      · intro H
        exact congrArg Subtype.val (hI H)
      · intro H
        exact congrArg embed (Subtype.ext H)
    unfold placedSlotLoad
    simp_rw [H']
    have HU := hu (label e.1) (Finset.mem_image_of_mem _ e.2)
    unfold binLoad at HU
    rw [Finset.sum_filter] at HU
    exact (Finset.sum_subtype T (fun _ => Iff.rfl)
      (fun f => if label f=label e.1 then x f else 0)).symm.trans_le HU
  · push_neg at H
    simp [placedSlotLoad,H]

/-- Place an extra selected head in the dedicated slot zero and put
all remaining jobs into the designated successor slots. -/
def extendSlotHead (T : Finset E) (e : E) {r : ℕ} (place : ↥(T.erase e) → Fin r)
    (j : ↥T) : Fin (r+1) :=
  open Classical in
  if H : j.1=e then 0
  else (place ⟨j.1,Finset.mem_erase.mpr ⟨H,j.2⟩⟩).succ

theorem extendSlotHead_zero (x : E → ℝ) (T : Finset E) (e : E) (he : e∈T)
    {r : ℕ} (place : ↥(T.erase e)→Fin r) :
    placedSlotLoad x T (extendSlotHead T e place) 0 = x e := by
  classical
  unfold placedSlotLoad
  rw [Finset.sum_eq_single (⟨e,he⟩ : ↥T)]
  · simp [extendSlotHead]
  · intro j _ hn
    have H : j.1≠e := fun H => hn (Subtype.ext H)
    simp [extendSlotHead,H]
  · simp

theorem extendSlotHead_succ (x : E → ℝ) (T : Finset E) (e : E) {r : ℕ}
    (place : ↥(T.erase e)→Fin r) (j : Fin r) :
    placedSlotLoad x T (extendSlotHead T e place) j.succ =
    placedSlotLoad x (T.erase e) place j := by
  classical
  unfold placedSlotLoad
  rw [Finset.univ_eq_attach (T.erase e)]
  let embed : ↥(T.erase e) ↪ ↥T :=
    ⟨fun k => ⟨k.1,(Finset.mem_erase.mp k.2).2⟩,fun _ _ H => Subtype.ext (congrArg (fun u : ↥T => u.1) H)⟩
  have H : (T.erase e).attach.map embed =
      (Finset.univ : Finset ↥T).filter (fun k => k.1≠e) := by
    ext k
    simp only [Finset.mem_map,Finset.mem_attach,true_and,Finset.mem_filter,Finset.mem_univ]
    constructor
    · rintro ⟨u,rfl⟩
      exact (Finset.mem_erase.mp u.2).1
    · intro H
      exact ⟨⟨k.1,Finset.mem_erase.mpr ⟨H,k.2⟩⟩,Subtype.ext rfl⟩
  have Hsum (k : ↥T) :
      (if extendSlotHead T e place k=j.succ then x k.1 else 0) =
        if _h : k.1≠e then (if extendSlotHead T e place k=j.succ then x k.1 else 0) else 0 := by
    by_cases h : k.1=e <;> simp [extendSlotHead,h,Ne.symm (Fin.succ_ne_zero j)]
  have Hsum' (k : ↥T) :
      (if extendSlotHead T e place k=j.succ then x k.1 else 0) =
        if k.1≠e then (if extendSlotHead T e place k=j.succ then x k.1 else 0) else 0 := Hsum k
  rw [show (∑ k : ↥T, if extendSlotHead T e place k=j.succ then x k.1 else 0) =
      ∑ k ∈ (Finset.univ : Finset ↥T).filter (fun k => k.1≠e),
        if extendSlotHead T e place k=j.succ then x k.1 else 0 from by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun k _ => Hsum' k),← H,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro u _
  have Hu := (Finset.mem_erase.mp u.2).1
  simp [embed,extendSlotHead,Hu]

/-- If head-plus-two-tail fits the number of unit slots, place the
actual selected jobs without splitting any of them. -/
theorem paired_jobs_to_unit_slots (x : E→ℝ) (T : Finset E) (r : ℕ)
    (hx : ∀ e∈T, 0≤x e ∧ x e≤1)
    (hpos : 1≤r)
    (hle : (∑ e∈T,x e)≤(r:ℝ))
    (e : E) (he : e∈T)
    (H : x e+2*(∑ f∈T.erase e,x f)≤(r:ℝ)) :
    ∃ place : ↥T→Fin r, ∀ j, placedSlotLoad x T place j≤1 := by
  classical
  by_cases B : r=1
  · subst r
    refine ⟨fun _ => 0,fun j => ?_⟩
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simp only [placedSlotLoad,if_pos rfl]
    exact (Finset.sum_subtype T (fun _ => Iff.rfl) x).symm.trans_le (by simpa using hle)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    have Hr : 2≤k+1 := by omega
    have Htail : (∑ f∈T.erase e,x f)≤((k+1:ℕ):ℝ)/2 := by
      linarith only [H,(hx e he).1]
    obtain ⟨label,hu,hcount⟩ := unit_packing_half_total (T.erase e) x
      (fun f hf => (hx f (Finset.mem_erase.mp hf).2).2) (k+1) Hr Htail
    obtain ⟨place,hplace⟩ := unitPacking_into_slots x (T.erase e) k label hu (by omega)
    refine ⟨extendSlotHead T e place,?_⟩
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [extendSlotHead_zero x T e he]
      exact (hx e he).2
    · rw [extendSlotHead_succ]
      exact hplace j

#print axioms unitPacking_into_slots
#print axioms extendSlotHead_succ
#print axioms paired_jobs_to_unit_slots
end
end FKS
