import Suite.FranklV10MaskedRegularForecast

namespace FranklV10MaskedCurveOptimizer
open Set Finset FranklV10Coupling FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
open FranklV10MaskedWorld FranklV10MaskedInfoLocal
noncomputable section

abbrev Binary (n : ℕ) := Fin n→Bool

def binaryBit {n : ℕ} (w : Binary n) (k : ℕ) : Bool := if h : k<n then w ⟨k,h⟩ else false

theorem binaryBit_fin {n : ℕ} (w : Binary n) (k : Fin n) : binaryBit w k=w k := by
  unfold binaryBit
  rw [dif_pos k.isLt]

def curveDomain {n : ℕ} (G : Finset (Binary n)) (s : ℝ) : Set (Binary n→ℝ) :=
  {p | (∀ w,0≤p w ∧ p w≤1) ∧ (∑ w,p w=1) ∧
    (∀ i : Fin n,(∑ w∈Finset.univ.filter (fun w : Binary n => w i=true),p w)=s) ∧
    (∀ w∉G,p w=0)}

theorem curveDomain_compact {n : ℕ} (G : Finset (Binary n)) (s : ℝ) :
    IsCompact (curveDomain G s) := by
  let box : Set (Binary n→ℝ) := Set.univ.pi (fun _ : Binary n => Icc (0:ℝ) 1)
  let norm : Set (Binary n→ℝ) := {p | ∑ w,p w=1}
  let mean : Set (Binary n→ℝ) := ⋂ i : Fin n,{p | ∑ w∈Finset.univ.filter (fun w : Binary n => w i=true),p w=s}
  let zeros : Set (Binary n→ℝ) := ⋂ (w : Binary n) (_ : w∉G),{p | p w=0}
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hn : IsClosed norm := isClosed_eq (continuous_finset_sum _ (fun _ _ => continuous_apply _)) continuous_const
  have hm : IsClosed mean := isClosed_iInter (fun _ => isClosed_eq
    (continuous_finset_sum _ (fun _ _ => continuous_apply _)) continuous_const)
  have hz : IsClosed zeros := isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
    isClosed_eq (continuous_apply _) continuous_const))
  have he : curveDomain G s=box∩(norm∩(mean∩zeros)) := by
    ext p
    simp [curveDomain,box,norm,mean,zeros,Pi.le_def,forall_and]
  rw [he]
  exact hbox.inter_right (hn.inter (hm.inter hz))

def curveObjective {n : ℕ} (p : Binary n→ℝ) : ℝ :=
  prefixEntropy Finset.univ p binaryBit n

theorem curveObjective_continuous (n : ℕ) : Continuous (curveObjective (n := n)) := by
  unfold curveObjective prefixEntropy prefixMass FranklV10MaskedProduct.eventMass
  apply continuous_finset_sum _
  intro a _
  apply entropyTerm_continuous.comp
  apply continuous_finset_sum _
  intro w _
  split_ifs
  · exact continuous_apply w
  · exact continuous_const

theorem normalized_law_curveWords {n : ℕ} {G : Finset (Binary n)} {s : ℝ}
    {p : Binary n→ℝ} (hp : p∈curveDomain G s) :
    ∃ X : Words (Binary n), X.support=Finset.univ ∧ X.mass=p ∧ X.bit=binaryBit ∧
      (∀ i : Fin n,siteRate X.support X.mass X.bit i=s) := by
  let X : Words (Binary n) := ⟨Finset.univ,p,binaryBit,fun w _ => (hp.1 w).1,hp.2.1⟩
  refine ⟨X,rfl,rfl,rfl,?_⟩
  intro i
  change (∑ w∈Finset.univ.filter (fun w : Binary n => binaryBit w i=true),p w)=s
  simp only [binaryBit_fin]
  exact hp.2.2.1 i

/-- Compactness ensures a genuine maximizing law whenever the
prescribed common-marginal class is nonempty. -/
theorem entropy_curve_max_exists {n : ℕ} (G : Finset (Binary n)) (s : ℝ)
    (h : (curveDomain G s).Nonempty) :
    ∃ p∈curveDomain G s,IsMaxOn curveObjective (curveDomain G s) p :=
  (curveDomain_compact G s).exists_isMaxOn h (curveObjective_continuous n).continuousOn

end
end FranklV10MaskedCurveOptimizer
#print axioms FranklV10MaskedCurveOptimizer.entropy_curve_max_exists
