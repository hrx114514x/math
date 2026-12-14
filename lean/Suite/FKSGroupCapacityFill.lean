import Suite.FKSGroupCapacityRefine

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {cap : V → ℕ} {x : E → ℝ}

def incidentEdges (ed : E → Finset V) (v : V) : Finset E :=
  Finset.univ.filter (fun e => v∈ed e)

def designatedLoad (ed : E → Finset V) (cap : V → ℕ) (x : E → ℝ)
    (pick : E → (v : V) → Option (Fin (cap v))) (v : V) (j : Fin (cap v)) : ℝ :=
  ∑ e ∈ incidentEdges ed v, if pick e v = some j then x e else 0

/-- An actual unsplit placement of the designated jobs in slots with
individual limits at most one, reserving room for every remaining job. -/
structure AnchorPlacement (ed : E → Finset V) (cap : V → ℕ) (x : E → ℝ) where
  anchor : E → V
  anchor_mem : ∀ e, anchor e∈ed e
  anchor_slot : ∀ e, Fin (cap (anchor e))
  pick : E → (v : V) → Option (Fin (cap v))
  anchor_pick : ∀ e, pick e (anchor e) = some (anchor_slot e)
  limit : (v : V) → Fin (cap v) → ℝ
  limit_le_one : ∀ v j, limit v j ≤ 1
  anchored_fits : ∀ v j, designatedLoad ed cap x pick v j ≤ limit v j
  total_fits : ∀ v, (∑ e ∈ incidentEdges ed v,x e) ≤ ∑ j,limit v j

def AnchorPlacement.unassigned (A : AnchorPlacement ed cap x) (v : V) : ℝ :=
  ∑ e ∈ incidentEdges ed v, if A.pick e v=none then x e else 0

def AnchorPlacement.remaining (A : AnchorPlacement ed cap x) (v : V) (j : Fin (cap v)) : ℝ :=
  A.limit v j - designatedLoad ed cap x A.pick v j

def AnchorPlacement.space (A : AnchorPlacement ed cap x) (v : V) : ℝ :=
  ∑ j,A.remaining v j

theorem AnchorPlacement.unassigned_nonneg (A : AnchorPlacement ed cap x) (hx : ∀ e, 0 ≤ x e) (v : V) :
    0 ≤ A.unassigned v := by
  unfold AnchorPlacement.unassigned
  apply Finset.sum_nonneg
  intro e _
  split <;> simp [hx]

theorem AnchorPlacement.remaining_nonneg (A : AnchorPlacement ed cap x) (v : V) (j : Fin (cap v)) :
    0 ≤ A.remaining v j :=
  sub_nonneg.mpr (A.anchored_fits v j)

theorem AnchorPlacement.space_nonneg (A : AnchorPlacement ed cap x) (v : V) : 0 ≤ A.space v :=
  Finset.sum_nonneg (fun j _ => A.remaining_nonneg v j)

theorem AnchorPlacement.unassigned_le_space (A : AnchorPlacement ed cap x) (v : V) :
    A.unassigned v ≤ A.space v := by
  have Hsum : (∑ j,designatedLoad ed cap x A.pick v j)+A.unassigned v =
      ∑ e ∈ incidentEdges ed v,x e := by
    unfold designatedLoad AnchorPlacement.unassigned
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    cases H : A.pick e v with
    | none => simp [H]
    | some j => simp [H]
  have H := A.total_fits v
  unfold AnchorPlacement.space AnchorPlacement.remaining
  rw [Finset.sum_sub_distrib]
  linarith only [H,Hsum]

theorem AnchorPlacement.no_space_zero_job (A : AnchorPlacement ed cap x)
    (hx : ∀ e, 0 ≤ x e) (e : E) (v : V) (he : v∈ed e)
    (hn : A.pick e v=none) (h0 : A.space v=0) : x e=0 := by
  have H := A.unassigned_le_space v
  have H₀ : e ∈ incidentEdges ed v := by simp [incidentEdges,he]
  have Hsingle := Finset.single_le_sum (s := incidentEdges ed v)
    (f := fun f => if A.pick f v=none then x f else 0)
    (fun f _ => by
      change 0 ≤ (if A.pick f v=none then x f else 0)
      split <;> simp [hx]) H₀
  have HS : x e ≤ A.unassigned v := by simpa [AnchorPlacement.unassigned,hn] using Hsingle
  rw [h0] at H
  exact le_antisymm (HS.trans H) (hx e)

def AnchorPlacement.allowed (A : AnchorPlacement ed cap x) (e : E) (v : V) :
    Finset (Fin (cap v)) :=
  match A.pick e v with
  | some k => {k}
  | none => Finset.univ

/-- Jobs with no unsplit assignment at this vertex are allocated
proportionally to the slack of every slot. -/
def AnchorPlacement.proportionalMass (A : AnchorPlacement ed cap x) (e : E) (v : V)
    (j : Fin (cap v)) : ℝ :=
  open Classical in
  match A.pick e v with
  | some k => if j=k then x e else 0
  | none => if 0<A.space v then x e*A.remaining v j/A.space v else 0

theorem AnchorPlacement.proportionalMass_ge (A : AnchorPlacement ed cap x) (hx : ∀ e, 0 ≤ x e)
    (e : E) (v : V) (j : Fin (cap v)) : 0 ≤ A.proportionalMass e v j := by
  unfold AnchorPlacement.proportionalMass
  split
  · split <;> simp [hx]
  · split
    next H => exact div_nonneg (mul_nonneg (hx e) (A.remaining_nonneg v j)) H.le
    next => exact le_rfl

theorem AnchorPlacement.proportional_incidence_mass (A : AnchorPlacement ed cap x) (hx : ∀ e, 0 ≤ x e)
    (e : E) (v : V) (he : v∈ed e) :
    (∑ j ∈ A.allowed e v,A.proportionalMass e v j)=x e := by
  classical
  cases HP : A.pick e v with
  | some j => simp [AnchorPlacement.allowed,AnchorPlacement.proportionalMass,HP]
  | none =>
    by_cases H : 0 < A.space v
    · simp only [AnchorPlacement.allowed,AnchorPlacement.proportionalMass,HP,if_pos H]
      rw [← Finset.sum_div,← Finset.mul_sum]
      change x e*A.space v/A.space v=x e
      exact (div_eq_iff H.ne').mpr rfl
    · have H0 : A.space v=0 := le_antisymm (le_of_not_gt H) (A.space_nonneg v)
      simp [AnchorPlacement.allowed,AnchorPlacement.proportionalMass,HP,H,
        A.no_space_zero_job hx e v he HP H0]

theorem AnchorPlacement.proportional_slot_limit (A : AnchorPlacement ed cap x) (hx : ∀ e, 0 ≤ x e)
    (v : V) (j : Fin (cap v)) :
    (∑ e ∈ incidentEdges ed v, if j∈A.allowed e v then A.proportionalMass e v j else 0)
      ≤ A.limit v j := by
  classical
  have Hsum (e : E) :
      (if j∈A.allowed e v then A.proportionalMass e v j else 0) =
        (if A.pick e v=some j then x e else 0)+
          if A.pick e v=none ∧ 0<A.space v then x e*A.remaining v j/A.space v else 0 := by
    cases HP : A.pick e v with
    | some k => by_cases H : j=k <;> simp [AnchorPlacement.allowed,AnchorPlacement.proportionalMass,HP,H,eq_comm]
    | none => simp [AnchorPlacement.allowed,AnchorPlacement.proportionalMass,HP]
  simp_rw [Hsum,Finset.sum_add_distrib]
  change designatedLoad ed cap x A.pick v j + _ ≤ _
  by_cases H : 0 < A.space v
  · simp only [H,and_true]
    have Hterm (e : E) :
        (if A.pick e v=none then x e*A.remaining v j/A.space v else 0) =
          (if A.pick e v=none then x e else 0)*A.remaining v j/A.space v := by
      split <;> simp
    simp_rw [Hterm,← Finset.sum_div,← Finset.sum_mul]
    change designatedLoad ed cap x A.pick v j + A.unassigned v*A.remaining v j/A.space v ≤ _
    have Hmul := mul_le_mul_of_nonneg_right (A.unassigned_le_space v) (A.remaining_nonneg v j)
    have Hbound := (div_le_div_of_nonneg_right Hmul H.le).trans_eq
      (show A.space v*A.remaining v j/A.space v=A.remaining v j by
        exact (div_eq_iff H.ne').mpr (mul_comm _ _))
    have Heq : A.remaining v j = A.limit v j-designatedLoad ed cap x A.pick v j := rfl
    linarith only [Hbound,Heq]
  · simp only [H,and_false,if_false,Finset.sum_const_zero,add_zero]
    exact A.anchored_fits v j

/-- Once anchored jobs have their legitimate fixed slots, the
remaining incidences can be split without changing any edge loads.
The stronger original slot limits remain valid. -/
def AnchorPlacement.fill (A : AnchorPlacement ed cap x) (hx : ∀ e, 0 ≤ x e) :
    AnchoredAllocation ed cap x where
  anchor := A.anchor
  anchor_mem := A.anchor_mem
  anchor_slot := A.anchor_slot
  allowed := A.allowed
  anchor_allowed := by intro e; simp [AnchorPlacement.allowed,A.anchor_pick e]
  mass := A.proportionalMass
  nonneg := A.proportionalMass_ge hx
  incidence_mass := A.proportional_incidence_mass hx
  slot_load := fun v j => (A.proportional_slot_limit hx v j).trans (A.limit_le_one v j)

#print axioms AnchorPlacement.proportional_slot_limit
#print axioms AnchorPlacement.fill
end
end FKS
