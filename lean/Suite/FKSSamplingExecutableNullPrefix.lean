import Suite.FKSSamplingExecutableNull

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
variable {E : Type} [DecidableEq E] [Fintype E]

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

/-- Gaussian output is canonically normalized at its first free
coordinate. All earlier columns admit no nonzero supported kernel. -/
theorem sampling_exec_null_first_free (C : List E) (R : List (E→ℚ)) (hC : C.Nodup)
    (d : E→ℚ) (hd : samplingExecNull C R=some d) :
    ∃ (P : List E) (f : E) (S : List E),
      C=P++f::S ∧ d f=1 ∧ samplingVectorIn (P++[f]) d ∧
      ∀ z,samplingVectorIn P z→samplingRowKernel R z→z=0 := by
  induction C generalizing R d with
  | nil => simp [samplingExecNull] at hd
  | cons c C ih =>
    obtain ⟨hc,hC'⟩ := List.nodup_cons.mp hC
    cases H : R.find? (fun p=>decide (p c≠0)) with
    | none =>
      simp only [samplingExecNull,H,Option.some.injEq] at hd
      subst d
      refine ⟨[],c,C,rfl,by simp [samplingQUnit],?_,?_⟩
      · intro e he
        have H : e≠c := by simpa using he
        simp [samplingQUnit,H]
      · intro z hz _
        exact funext (fun e=>hz e List.not_mem_nil)
    | some p =>
      have hP : p∈R := List.mem_of_find?_eq_some H
      have hp : p c≠0 :=
        of_decide_eq_true (List.find?_some (p := fun q : E→ℚ => decide (q c≠0)) H)
      let T := R.map (samplingRowEliminate c p)
      have Hprog : samplingExecNull (c::C) R =
          (samplingExecNull C T).map (fun d e=>d e+(-samplingQDot p d/p c)*samplingQUnit c e) := by
        simp only [samplingExecNull,H,T]
      rw [Hprog] at hd
      cases Hnext : samplingExecNull C T with
      | none => simp [Hnext] at hd
      | some w =>
        rw [Hnext] at hd
        change some (fun e=>w e+(-samplingQDot p w/p c)*samplingQUnit c e)=some d at hd
        have HE := Option.some.inj hd
        subst d
        obtain ⟨Q,f,S,hC,hF,hSupport,hInd⟩ := ih T hC' w Hnext
        have hf : f∈C := by rw [hC]; simp
        have hfc : f≠c := fun H=>hc (H ▸ hf)
        refine ⟨c::Q,f,S,by rw [hC]; rfl,by simp [samplingQUnit,hfc,hF],?_,?_⟩
        · intro e he
          have Hc : e≠c := fun H=>he (H ▸ List.mem_cons_self)
          have Hq : e∉Q++[f] := fun H=>he (List.mem_cons_of_mem _ H)
          simp [samplingQUnit,Hc,hSupport e Hq]
        · intro v hv hK
          let v' (e : E) := v e+(-v c)*samplingQUnit c e
          have hs (e : E) (he : e∉Q) : v' e=0 := by
            by_cases Hec : e=c
            · subst e
              simp [v',samplingQUnit]
            · have HM : e∉c::Q := by simpa [Hec] using he
              simp [v',samplingQUnit,Hec,hv e HM]
          have hk : samplingRowKernel T v' := by
            intro r hr
            obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
            have HZ : samplingRowEliminate c p a c=0 := by
              unfold samplingRowEliminate
              rw [div_mul_cancel₀ _ hp,sub_self]
            unfold v'
            rw [qdot_update,HZ,mul_zero,add_zero,qdot_eliminate,hK a ha,hK p hP,mul_zero,sub_zero]
          have hv' := hInd v' hs hk
          have HSum := congrArg (samplingQDot p) hv'
          have HC : v c=0 := by
            change samplingQDot p (fun e=>v e+(-v c)*samplingQUnit c e)=samplingQDot p 0 at HSum
            rw [qdot_update,hK p hP,zero_add,show samplingQDot p 0=0 by simp [samplingQDot]] at HSum
            exact neg_eq_zero.mp ((mul_eq_zero.mp HSum).resolve_right hp)
          funext e
          have HH := congrFun hv' e
          simpa [v',HC] using HH

#print axioms sampling_exec_null_first_free
end FKS
