import Suite.FKSSamplingExecutableDecomposition
import Suite.FKSSamplingMassDenominator

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5200000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

private theorem exec_extend_denominator (q : ℚ) (a d c : ℤ) (hc : 0<c)
    (h : q=(a:ℚ)/(d:ℚ)) : q=((a*c:ℤ):ℚ)/((d*c:ℤ):ℚ) := by
  rw [h]
  push_cast
  have HH : (c:ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  exact (mul_div_mul_right _ _ HH).symm

/-- The weight bound applies to the ordered program's literal output.
The induction uses its chosen row and its emitted coefficient, not
an alternative existential atom list. -/
theorem sampling_exec_decomposition_denominator (rows : List I) (cols : List E)
    (hRows : ∀ i,i∈rows) (hCols : ∀ e,e∈cols) (hnd : cols.Nodup)
    (A : I→E→ℤ) (b : I→ℤ) (B : ℤ) (hB : 1≤B) :
    let qA : I→E→ℚ := fun i e=>A i e
    let qb : I→ℚ := fun i=>b i
    (∀ y ∈ samplingRealPolytope qA qb, ∀ e, 0 ≤ y e ∧ y e ≤ 1) →
    (∀ y ∈ samplingRealPolytope qA qb, ∀ i, (qb i:ℝ)-1≤samplingRealRowValue qA y i) →
    (∀ y : E→ℚ, (fun e=>(y e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ →
       ∃ (C : ℤ) (Y : E→ℤ), 0<C ∧ C≤B ∧ ∀ e,y e=(Y e:ℚ)/(C:ℚ)) →
    ∀ (n : ℕ) (x : E→ℚ) (L : List ((E→ℚ)×ℚ)) (t : ℚ) (T D : ℤ) (W : E→ℤ),
      (∀ i,samplingRowValue qA x i≤qb i) →
      Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)<n →
      samplingExecBasicDecompose rows cols qA qb n x=some L →
      0<t → 0<D → t=(T:ℚ)/(D:ℚ) →
      (∀ e,t*x e=(W e:ℚ)/(D:ℚ)) →
      ∃ C : ℤ, 0<C ∧ C≤B^(Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)) ∧
        ∀ a∈L,∃ p : ℤ,t*a.2=(p:ℚ)/((D*C:ℤ):ℚ) := by
  classical
  intro qA qb hBounds hWidth hDen n
  have hLen : cols.length=Fintype.card E := by
    have H : cols.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun e=>List.mem_toFinset.mpr (hCols e))
    have HH := congrArg Finset.card H
    simpa [List.toFinset_card_of_nodup hnd] using HH
  let r (u : E→ℚ) := Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb u)
  induction n with
  | zero => intro x L t T D W hx hFuel; omega
  | succ n ih =>
    intro x L t T D W hx hFuel hProgram ht hD hT hW
    obtain ⟨y,hWalk,hy,hY,hSub⟩ := sampling_exec_walk_correct rows cols hRows hCols hnd
      qA qb hBounds (cols.length+1) x hx (by rw [hLen]; omega)
    by_cases hSame : x=y
    · subst y
      have hTest : cols.all (fun e=>decide (x e=x e))=true := List.all_eq_true.mpr (by simp)
      have hL : [(x,1)]=L := by simpa [samplingExecBasicDecompose,hWalk,hTest] using hProgram
      subst L
      refine ⟨1,by decide,one_le_pow₀ hB,?_⟩
      intro a ha
      have HE : a=(x,1) := by simpa using ha
      subst a
      exact ⟨T,by simpa using hT⟩
    have hTest : cols.all (fun e=>decide (x e=y e))=false := by
      apply Bool.eq_false_iff.mpr
      intro H
      apply hSame
      funext e
      exact of_decide_eq_true (List.all_eq_true.mp H e (hCols e))
    let d (e : E) := x e-y e
    have hDne : d≠0 := by
      intro h
      apply hSame
      funext e
      exact sub_eq_zero.mp (congrFun h e)
    have hEval (i : I) : samplingRowValue qA d i=samplingRowValue qA x i-samplingRowValue qA y i := by
      unfold samplingRowValue d
      simp only [mul_sub,Finset.sum_sub_distrib]
    have hKer (i : I) (hi : i∈samplingTightRows qA qb x) : samplingRowValue qA d i=0 := by
      rw [hEval,(sampling_tight_row_mem _ _ _ _).mp hi,
        (sampling_tight_row_mem _ _ _ _).mp (hSub hi),sub_self]
    obtain ⟨j,u,hExec,hu,hDj,hU,hZ,_,_,hRank⟩ :=
      sampling_exec_boundary_correct rows hRows qA qb x d hx hKer
        (sampling_nonzero_direction_has_positive_slope qA qb hBounds x d hx hDne)
    let z (e : E) := x e+u*d e
    let α := u/(1+u)
    let γ := 1/(1+u)
    let μ := t*α
    have hDD : 0<1+u := add_pos zero_lt_one hu
    have hγα : α+γ=1 := by
      unfold α γ
      rw [← add_div,add_comm u 1,div_self hDD.ne']
    have hRem : t-μ=t*γ := by
      unfold μ
      have H : γ=1-α := by linarith only [hγα]
      rw [H]
      ring
    have hPos : 0<t-μ := hRem ▸ mul_pos ht (div_pos zero_lt_one hDD)
    have hSJ : 0<qb j-samplingRowValue qA y j := by
      rw [hEval] at hDj
      have := hx j
      linarith
    have Hμ : μ=((b j:ℚ)*t-samplingRowValue qA (fun e=>t*x e) j)/
        ((b j:ℚ)-samplingRowValue qA y j) := by
      have HU := (eq_div_iff hDj.ne').mp hU
      have HJ : qb j-samplingRowValue qA y j=(1+u)*samplingRowValue qA d j := by
        calc
          _ = (qb j-samplingRowValue qA x j)+samplingRowValue qA d j := by rw [hEval]; ring
          _ = _ := by rw [← HU]; ring
      unfold μ α
      rw [sampling_rational_row_smul]
      change _ = (qb j*t-t*samplingRowValue qA x j)/(qb j-samplingRowValue qA y j)
      -- expand the displayed quotient with the pivot identity
      have HH : qb j*t-t*samplingRowValue qA x j=t*(qb j-samplingRowValue qA x j) := by ring
      rw [HH,← HU,HJ]
      field_simp [hDD.ne',hDj.ne'] <;> ring
    have hVertex (e : E) : x e=α*y e+γ*z e := by
      unfold α γ z d
      field_simp [hDD.ne'] <;> ring
    have HRes (e : E) : (t-μ)*z e=t*x e-μ*y e := by
      rw [hRem,hVertex]
      unfold μ
      ring
    obtain ⟨Cs,Y,hCs,hCB,hYC⟩ := hDen y hy
    let h := b j*Cs-∑ e,A j e*Y e
    let k := b j*T-∑ e,A j e*W e
    have hWidth' : (b j:ℚ)-1≤samplingRowValue qA y j := by
      have H := hWidth _ hy.1 j
      rw [← sampling_cast_row_value] at H
      have HH : (qb j-1:ℚ)≤samplingRowValue qA y j := by exact_mod_cast H
      exact HH
    obtain ⟨hh,hHC,hMu,hNewT,hNewW⟩ :=
      sampling_mass_denominator_one_factor A b t (fun e=>t*x e) y T D Cs W Y hD hCs
        hT hW hYC j hSJ hWidth'
    have hRank' : r z<r x := by
      have hlt : Module.finrank ℚ (samplingTightRowSpan qA qb x) <
          Module.finrank ℚ (samplingTightRowSpan qA qb z) :=
        Submodule.finrank_lt_finrank_of_lt hRank
      have hle : Module.finrank ℚ (samplingTightRowSpan qA qb z)≤Fintype.card E := by
        simpa only [Module.finrank_fintype_fun_eq_card] using
          Submodule.finrank_le (samplingTightRowSpan qA qb z)
      unfold r
      omega
    have hFuel' : r z<n := by change r x<n+1 at hFuel; omega
    obtain ⟨L',hRun,_,_,_⟩ := sampling_exec_basic_decomposition_correct rows cols
      hRows hCols hnd qA qb hBounds n z hZ hFuel'
    have hActual : L=(y,α)::L'.map (fun a=>(a.1,γ*a.2)) := by
      have hExec' : samplingExecBoundary rows qA qb x (fun e=>x e-y e)=some (j,u) := hExec
      have hRun' : samplingExecBasicDecompose rows cols qA qb n (fun e=>x e+u*(x e-y e))=some L' := hRun
      have HP : samplingExecBasicDecompose rows cols qA qb (n+1) x =
          some ((y,α)::L'.map (fun a=>(a.1,γ*a.2))) := by
        simp only [samplingExecBasicDecompose,hWalk,hTest,Bool.false_eq_true,if_false,hExec',hRun',α,γ]
        rfl
      exact Option.some.inj (hProgram.symm.trans HP)
    obtain ⟨C,hC,hBound,hAtoms⟩ := ih z L' (t-μ) (T*h-Cs*k) (D*h) (fun e=>h*W e-k*Y e)
      hZ hFuel' hRun hPos (mul_pos hD hh) (Hμ.symm ▸ hNewT)
      (fun e=>by rw [HRes,Hμ]; exact hNewW e)
    refine ⟨h*C,mul_pos hh hC,?_,?_⟩
    · change h*C≤B^(r x)
      calc
        _ ≤ B*B^(r z) := mul_le_mul (hHC.trans hCB) hBound hC.le (by positivity)
        _ = B^(r z+1) := by rw [pow_succ,mul_comm]
        _ ≤ _ := pow_le_pow_right₀ hB (by omega)
    · intro a ha
      rw [hActual] at ha
      rcases List.mem_cons.mp ha with HE|HE
      · subst a
        refine ⟨Cs*k*C,?_⟩
        rw [← mul_assoc]
        exact exec_extend_denominator μ (Cs*k) (D*h) C hC (Hμ.symm ▸ hMu)
      · obtain ⟨v,hV,rfl⟩ := List.mem_map.mp HE
        obtain ⟨p,hp⟩ := hAtoms v hV
        refine ⟨p,?_⟩
        change t*(γ*v.2)=(p:ℚ)/((D*(h*C):ℤ):ℚ)
        rw [← mul_assoc,← hRem,← mul_assoc D h C]
        exact hp

#print axioms sampling_exec_decomposition_denominator
end FKS
