import Suite.FKSRetainBudgetCriticalChoice

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V}


/-- Exact unscaled boundary law: unlike a critical counterexample, it
      need not have any strict radial factor or strict neighborhood margin. -/
structure EqualityBoundaryLaw (ed : E → Finset V) where
  x : E → ℝ
  w : E → ℝ
  law : Finset E → ℝ
  extreme : x ∈ (fracSet ed).extremePoints ℝ
  fractional_pos : ∀ e, 0 < x e
  weight_pos : ∀ e, 0 < w e
  law_valid : Law ed law
  marginals_exact : ∀ e, marginal law e = edgeMass ed x e
  maximizing : ∀ m, 0 < law m → MaximalWeight ed w m
  no_singleton : ∀ e, 2 ≤ (ed e).card

theorem EqualityBoundaryLaw.support_no_parallel (d : EqualityBoundaryLaw ed) :
    Function.Injective ed := by
  intro e f hef
  apply (feasible_all_columns_independent ed d.x d.extreme d.fractional_pos).injective
  funext v
  simp [incidence,hef]

def EqualityBoundaryLaw.assignment (d : EqualityBoundaryLaw ed)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s) : BlockerAssignment ed d.w s :=
  chooseBlockerAssignment ed d.w s he d.weight_pos (d.maximizing s hs)

def EqualityBoundaryLaw.catalogue (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) :
    RetainedStarCatalogue ed ((d.assignment he s hs).partLabel c) :=
  (d.assignment he s hs).starCatalogue c d.x v₀ d.weight_pos (d.maximizing s hs) he
    d.extreme.1 d.no_singleton d.support_no_parallel

theorem EqualityBoundaryLaw.cover_exists (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (t : Finset E) (ht : 0 < d.law t) :
    let B := d.catalogue v₀ he s hs c
    ∃ cover : E → E, ∀ e, B.isLeaf e → B.creditData.active t ((d.assignment he s hs).partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e) := by
  let A := d.assignment he s hs
  let B := d.catalogue v₀ he s hs c
  exact A.catalogue_cover_function c B t d.weight_pos (d.maximizing s hs) (d.maximizing t ht) he
    (A.catalogue_star_pivots c d.x v₀ d.weight_pos (d.maximizing s hs) he
      d.extreme.1 d.no_singleton d.support_no_parallel)

def EqualityBoundaryLaw.cover (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (t : Finset E) : E → E := open Classical in
  if ht : 0 < d.law t then (d.cover_exists v₀ he s hs c t ht).choose else id

theorem EqualityBoundaryLaw.cover_spec (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (t : Finset E) (ht : 0 < d.law t) (e : E)
    (hLeaf : (d.catalogue v₀ he s hs c).isLeaf e)
    (hActive : (d.catalogue v₀ he s hs c).creditData.active t ((d.assignment he s hs).partLabel c e)) :
    d.cover v₀ he s hs c t e ∈ t ∧
      (d.catalogue v₀ he s hs c).leaf e ∈ ed (d.cover v₀ he s hs c t e) := by
  classical
  unfold EqualityBoundaryLaw.cover
  rw [dif_pos ht]
  exact (d.cover_exists v₀ he s hs c t ht).choose_spec e hLeaf hActive

def EqualityBoundaryLaw.sampleResidual (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (t : Finset E) : ℝ :=
  (d.catalogue v₀ he s hs c).totalResidual (fun t e => (ed (d.cover v₀ he s hs c t e)).card) t

def EqualityBoundaryLaw.fee (d : EqualityBoundaryLaw ed)
    (he : ∀ e, (ed e).Nonempty) (s t : Finset E) : ℝ := open Classical in
  if hs : 0 < d.law s then ∑ e ∈ t, ordinaryChoiceMean (d.assignment he s hs) e else 0

def EqualityBoundaryLaw.residualMean (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s t : Finset E) : ℝ := open Classical in
  if hs : 0 < d.law s then
    (d.assignment he s hs).tieResidualMean (d.sampleResidual v₀ he s hs) t else 0

theorem EqualityBoundaryLaw.residualMean_nonneg (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s t : Finset E) : 0 ≤ d.residualMean v₀ he s t := by
  unfold EqualityBoundaryLaw.residualMean
  split
  · rename_i hs
    exact (d.assignment he s hs).tieResidualMean_nonneg _ (fun c t' =>
      (d.catalogue v₀ he s hs c).totalResidual_nonneg _ t') t
  · exact le_rfl


#print axioms EqualityBoundaryLaw.support_no_parallel
#print axioms EqualityBoundaryLaw.cover_spec
end
end FKS
