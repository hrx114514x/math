import Suite.FKSSamplingExecutableComponents

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3300000
variable {A : Type} [DecidableEq A] [Fintype A]

/-- One explicit exhaustive scan of U × all vertices. Each pair is
tested once; the old existential filter can short-circuit, so it uses
no more adjacency queries than this canonical evaluator. -/
def samplingGraphGrowCharged (r : A→A→Prop) [DecidableRel r] (U : Finset A) :
    Finset A×ℕ :=
  let candidates := U.product (Finset.univ : Finset A)
  (U ∪ ((candidates.filter (fun p=>r p.1 p.2)).image Prod.snd),candidates.card)

theorem sampling_graph_grow_charged_result (r : A→A→Prop) [DecidableRel r] (U : Finset A) :
    (samplingGraphGrowCharged r U).1=samplingGraphGrow r U := by
  ext v
  simp only [samplingGraphGrowCharged,samplingGraphGrow,Finset.mem_union,
    Finset.mem_image,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and,and_true]
  constructor
  · rintro (hv|⟨⟨w,z⟩,⟨hw,hr⟩,rfl⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨w,(Finset.mem_product.mp hw).1,hr⟩
  · rintro (hv|⟨w,hw,hr⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨(w,v),⟨Finset.mem_product.mpr ⟨hw,Finset.mem_univ _⟩,hr⟩,rfl⟩

/-- Instrumented exact reachability, same fuel and reached state as
the actual threshold-component routine. -/
def samplingGraphReachCharged (r : A→A→Prop) [DecidableRel r] (a : A) : ℕ→Finset A×ℕ
  | 0 => ({a},0)
  | n+1 =>
    let prev := samplingGraphReachCharged r a n
    let next := samplingGraphGrowCharged r prev.1
    (next.1,prev.2+next.2)

theorem sampling_graph_reach_charged_result (r : A→A→Prop) [DecidableRel r] (a : A)
    (n : ℕ) : (samplingGraphReachCharged r a n).1=samplingGraphReach r a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [samplingGraphReachCharged,samplingGraphReach,sampling_graph_grow_charged_result,ih]

theorem sampling_graph_reach_charged_budget (r : A→A→Prop) [DecidableRel r] (a : A)
    (n : ℕ) : (samplingGraphReachCharged r a n).2≤n*(Fintype.card A)^2 := by
  induction n with
  | zero => simp [samplingGraphReachCharged]
  | succ n ih =>
    simp only [samplingGraphReachCharged,samplingGraphGrowCharged,Finset.card_product,
      Finset.card_univ,Nat.succ_mul,pow_two]
    exact Nat.add_le_add (by simpa only [pow_two] using ih)
      (by
        have HC : ((samplingGraphReachCharged r a n).1.product (Finset.univ : Finset A)).card =
            (samplingGraphReachCharged r a n).1.card * Fintype.card A := by
          exact (Finset.card_product _ _).trans (congrArg _ Finset.card_univ)
        rw [HC]
        exact Nat.mul_le_mul_right _ (Finset.card_le_univ _))

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingReachComponentCharged (ed : E→Finset V) (s t : Finset E) (root : ↥s⊕↥t) :
    Finset (↥s⊕↥t)×ℕ :=
  samplingGraphReachCharged (matchingLinkAdj ed s t) root (s.card+t.card)

theorem sampling_reach_component_charged_result (ed : E→Finset V) (s t : Finset E)
    (root : ↥s⊕↥t) :
    (samplingReachComponentCharged ed s t root).1=samplingReachComponent ed s t root :=
  sampling_graph_reach_charged_result _ _ _

theorem sampling_reach_component_charged_budget (ed : E→Finset V) (s t : Finset E)
    (root : ↥s⊕↥t) :
    (samplingReachComponentCharged ed s t root).2≤(s.card+t.card)^3 := by
  have H := sampling_graph_reach_charged_budget (matchingLinkAdj ed s t) root (s.card+t.card)
  have HC : Fintype.card (↥s⊕↥t)=s.card+t.card := by simp
  rw [HC] at H
  convert H using 1
  ring

/-- One component search is shared by the two projections. Literally
the old projections filter through the same fixed reachability value. -/
def samplingReachSidesCharged (ed : E→Finset V) (s t : Finset E) (root : ↥s⊕↥t) :
    (Finset E×Finset E)×ℕ :=
  let R := samplingReachComponentCharged ed s t root
  let a := (s.attach.filter (fun e=>Sum.inl e∈R.1)).image Subtype.val
  let b := (t.attach.filter (fun e=>Sum.inr e∈R.1)).image Subtype.val
  ((a,b),R.2)

theorem sampling_reach_sides_charged_result (ed : E→Finset V) (s t : Finset E)
    (root : ↥s⊕↥t) :
    (samplingReachSidesCharged ed s t root).1=
      (samplingReachLeft ed s t root,samplingReachRight ed s t root) := by
  simp only [samplingReachSidesCharged,samplingReachLeft,samplingReachRight,
    sampling_reach_component_charged_result]

theorem sampling_reach_sides_charged_budget (ed : E→Finset V) (s t : Finset E)
    (root : ↥s⊕↥t) :
    (samplingReachSidesCharged ed s t root).2≤(s.card+t.card)^3 :=
  sampling_reach_component_charged_budget ed s t root

#print axioms sampling_reach_sides_charged_result
#print axioms sampling_reach_sides_charged_budget
end FKS
