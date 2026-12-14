import Suite.FKSSamplingExecutableBoundary

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4400000
variable {E : Type} [DecidableEq E] [Fintype E]

def samplingQDot (r d : E→ℚ) : ℚ := ∑ e,r e*d e

def samplingQUnit (c : E) (e : E) : ℚ := if e=c then 1 else 0

def samplingRowEliminate (c : E) (p r : E→ℚ) (e : E) : ℚ :=
  r e-(r c/p c)*p e

/-- Ordinary exact Gaussian elimination, with leftmost nonzero pivot.
A free coordinate is set to one, then back substitution recovers one
nonzero null vector. No enumeration of candidate vectors is used. -/
def samplingExecNull : List E → List (E→ℚ) → Option (E→ℚ)
  | [],_ => none
  | c::cs,R =>
    match R.find? (fun p=>decide (p c≠0)) with
    | none => some (samplingQUnit c)
    | some p => (samplingExecNull cs (R.map (samplingRowEliminate c p))).map
        (fun d e=>d e+(-samplingQDot p d/p c)*samplingQUnit c e)

private theorem qdot_unit (r : E→ℚ) (c : E) :
    samplingQDot r (samplingQUnit c)=r c := by
  simp [samplingQDot,samplingQUnit,mul_ite,Finset.sum_ite_eq']

private theorem qdot_update (r d : E→ℚ) (c : E) (q : ℚ) :
    samplingQDot r (fun e=>d e+q*samplingQUnit c e)=samplingQDot r d+q*r c := by
  rw [← qdot_unit r c]
  unfold samplingQDot
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem qdot_eliminate (r p d : E→ℚ) (c : E) :
    samplingQDot (samplingRowEliminate c p r) d=samplingQDot r d-(r c/p c)*samplingQDot p d := by
  unfold samplingQDot samplingRowEliminate
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

def samplingVectorIn (C : List E) (d : E→ℚ) : Prop := ∀ e,e∉C→d e=0

def samplingRowKernel (R : List (E→ℚ)) (d : E→ℚ) : Prop :=
  ∀ r∈R,samplingQDot r d=0

/-- Soundness and completeness of the executable homogeneous solver,
including the no-free-coordinate certificate used to recognize vertices. -/
theorem sampling_exec_null_correct (C : List E) (R : List (E→ℚ)) (hC : C.Nodup) :
    (∀ d,samplingExecNull C R=some d →
      d≠0 ∧ samplingVectorIn C d ∧ samplingRowKernel R d) ∧
    (samplingExecNull C R=none →
      ∀ d,samplingVectorIn C d → samplingRowKernel R d → d=0) := by
  induction C generalizing R with
  | nil =>
    refine ⟨fun d H=>by simp [samplingExecNull] at H,fun _ d h _=>?_⟩
    exact funext (fun e=>h e (List.not_mem_nil))
  | cons c C ih =>
    obtain ⟨hc,hC'⟩ := List.nodup_cons.mp hC
    cases H : R.find? (fun p=>decide (p c≠0)) with
    | none =>
      simp only [samplingExecNull,H,Option.some.injEq,reduceCtorEq,false_implies,and_true]
      intro d hd
      subst d
      refine ⟨?_,?_,?_⟩
      · intro HE
        have Hc := congrFun HE c
        norm_num [samplingQUnit] at Hc
      · intro e he
        have hn : e≠c := fun h=>he (h ▸ List.mem_cons_self)
        simp [samplingQUnit,hn]
      · intro r hr
        have hn := List.find?_eq_none.mp H r hr
        rw [qdot_unit]
        by_contra HE
        exact hn (by simpa using HE)
    | some p =>
      have hP : p∈R := List.mem_of_find?_eq_some H
      have hp : p c≠0 := of_decide_eq_true (List.find?_some (p := fun q : E→ℚ => decide (q c≠0)) H)
      let S := R.map (samplingRowEliminate c p)
      have hs := ih S hC'
      have Hprog : samplingExecNull (c::C) R =
          (samplingExecNull C S).map (fun d e=>d e+(-samplingQDot p d/p c)*samplingQUnit c e) := by
        simp only [samplingExecNull,H,S]
      have hZ (r : E→ℚ) : samplingRowEliminate c p r c=0 := by
        unfold samplingRowEliminate
        rw [div_mul_cancel₀ _ hp,sub_self]
      constructor
      · intro d hd
        rw [Hprog] at hd
        cases Hnext : samplingExecNull C S with
        | none => simp [Hnext] at hd
        | some z =>
          rw [Hnext] at hd
          change some (fun e=>z e+(-samplingQDot p z/p c)*samplingQUnit c e) = some d at hd
          have HE := Option.some.inj hd
          subst d
          obtain ⟨hz,hSupport,hKernel⟩ := hs.1 z Hnext
          have hzc := hSupport c hc
          obtain ⟨e,he⟩ := Function.ne_iff.mp hz
          have hec : e≠c := fun h=>he (h.symm ▸ hzc)
          refine ⟨?_,?_,?_⟩
          · intro hzero
            have HZ := congrFun hzero e
            simp [samplingQUnit,hec] at HZ
            exact he HZ
          · intro f hf
            have hf' : f∉C := fun HM=>hf (List.mem_cons_of_mem _ HM)
            have hfc : f≠c := fun HH=>hf (HH ▸ List.mem_cons_self)
            simp [samplingQUnit,hfc,hSupport f hf']
          · intro r hr
            have HZ := hKernel (samplingRowEliminate c p r) (List.mem_map.mpr ⟨r,hr,rfl⟩)
            rw [qdot_eliminate] at HZ
            rw [qdot_update]
            calc
              _ = samplingQDot r z-(r c/p c)*samplingQDot p z := by simp only [div_eq_mul_inv]; ring
              _ = 0 := HZ
      · intro hNone d hd hKer
        have HN : samplingExecNull C S=none := by
          rw [Hprog] at hNone
          cases HNext : samplingExecNull C S <;> simp_all
        let d' (e : E) := d e+(-d c)*samplingQUnit c e
        have hSupport : samplingVectorIn C d' := by
          intro e he
          by_cases Hec : e=c
          · subst e
            simp [d',samplingQUnit]
          · have HE : e∉c::C := by simpa [Hec] using he
            simp [d',samplingQUnit,Hec,hd e HE]
        have hD : samplingRowKernel S d' := by
          intro r hr
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
          unfold d'
          rw [qdot_update,hZ,mul_zero,add_zero,qdot_eliminate,hKer a ha,hKer p hP,mul_zero,sub_zero]
        have HZero := hs.2 HN d' hSupport hD
        have HSum := congrArg (samplingQDot p) HZero
        have HPc : d c=0 := by
          change samplingQDot p (fun e=>d e+(-d c)*samplingQUnit c e)=samplingQDot p 0 at HSum
          rw [qdot_update,hKer p hP,zero_add,show samplingQDot p 0=0 by simp [samplingQDot]] at HSum
          exact neg_eq_zero.mp ((mul_eq_zero.mp HSum).resolve_right hp)
        funext e
        have HH := congrFun HZero e
        simpa [d',HPc] using HH

#print axioms sampling_exec_null_correct
end FKS
