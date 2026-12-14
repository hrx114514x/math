import Suite.FKSSamplingExecutableDenominator

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- Observe every actual face root of the ordered decomposition together
with its residual mass. The branch tests and boundary selection are literal. -/
def samplingExecDecompositionRoots (rows : List I) (cols : List E)
    (A : I→E→ℚ) (b : I→ℚ) : ℕ→(E→ℚ)→ℚ→List ((E→ℚ)×ℚ)
  | 0,_,_ => []
  | n+1,x,t =>
    (x,t)::(match samplingExecWalk rows cols A b (cols.length+1) x with
      | none => []
      | some y =>
        if cols.all (fun e=>decide (x e=y e)) then []
        else
          let d (e : E) := x e-y e
          match samplingExecBoundary rows A b x d with
          | none => []
          | some (_,u) =>
            samplingExecDecompositionRoots rows cols A b n (fun e=>x e+u*d e) (t*(1/(1+u))))

/-- Input and every relative-face root of actual executable decomposition:
the residual mass and unnormalized coordinate vector gain at most one
bounded denominator factor per rank increase. -/
theorem sampling_exec_decomposition_roots_grid (rows : List I) (cols : List E)
    (hRows : ∀ i,i∈rows) (hCols : ∀ e,e∈cols) (hnd : cols.Nodup)
    (A : I→E→ℤ) (b : I→ℤ) (B : ℤ) (hB : 1≤B) :
    let qA : I→E→ℚ := fun i e=>A i e
    let qb : I→ℚ := fun i=>b i
    (∀ y ∈ samplingRealPolytope qA qb, ∀ e, 0 ≤ y e ∧ y e ≤ 1) →
    (∀ y ∈ samplingRealPolytope qA qb, ∀ i, (qb i:ℝ)-1≤samplingRealRowValue qA y i) →
    (∀ y : E→ℚ, (fun e=>(y e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ →
       ∃ (C : ℤ) (Y : E→ℤ), 0<C ∧ C≤B ∧ ∀ e,y e=(Y e:ℚ)/(C:ℚ)) →
    ∀ (n : ℕ) (x : E→ℚ) (t : ℚ) (T D : ℤ) (W : E→ℤ),
      (∀ i,samplingRowValue qA x i≤qb i) →
      Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)<n →
      0<t → t≤1 → 0<D → t=(T:ℚ)/(D:ℚ) →
      (∀ e,t*x e=(W e:ℚ)/(D:ℚ)) →
      ∀ a∈samplingExecDecompositionRoots rows cols qA qb n x t,
        0<a.2 ∧ a.2≤1 ∧
        (∀ e,0≤a.1 e∧a.1 e≤1) ∧
        ∃ (C T' : ℤ) (W' : E→ℤ), 0<C ∧
          C≤D*B^(Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)) ∧
          a.2=(T':ℚ)/(C:ℚ) ∧ ∀ e,a.2*a.1 e=(W' e:ℚ)/(C:ℚ) := by
  classical
  intro qA qb hBounds hWidth hDen n
  have hLen : cols.length=Fintype.card E := by
    have H : cols.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun e=>List.mem_toFinset.mpr (hCols e))
    have HH := congrArg Finset.card H
    simpa [List.toFinset_card_of_nodup hnd] using HH
  let r (u : E→ℚ) := Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb u)
  induction n with
  | zero => intro x t T D W hx hFuel; omega
  | succ n ih =>
    intro x t T D W hx hFuel ht ht1 hD hT hW a ha
    obtain ⟨y,hWalk,hy,hY,hSub⟩ := sampling_exec_walk_correct rows cols hRows hCols hnd
      qA qb hBounds (cols.length+1) x hx (by rw [hLen]; omega)
    have hCurrent :
        0<t ∧ t≤1 ∧ (∀ e,0≤x e∧x e≤1) ∧
          ∃ (C T' : ℤ) (W' : E→ℤ), 0<C ∧ C≤D*B^(r x) ∧
            t=(T':ℚ)/(C:ℚ) ∧ ∀ e,t*x e=(W' e:ℚ)/(C:ℚ) := by
      have hxR : (fun e=>(x e:ℝ))∈samplingRealPolytope qA qb := by
        intro i
        have H : (samplingRowValue qA x i:ℝ)≤(qb i:ℝ) := by exact_mod_cast hx i
        rwa [sampling_cast_row_value] at H
      refine ⟨ht,ht1,fun e=>?_,D,T,W,hD,?_,hT,hW⟩
      · obtain ⟨H,J⟩ := hBounds _ hxR e
        exact ⟨by exact_mod_cast H,by exact_mod_cast J⟩
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hB) hD.le
    by_cases hSame : x=y
    · subst y
      have hTest : cols.all (fun e=>decide (x e=x e))=true := List.all_eq_true.mpr (by simp)
      simp [samplingExecDecompositionRoots,hWalk] at ha
      subst a
      exact hCurrent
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
    have hExec' : samplingExecBoundary rows qA qb x (fun e=>x e-y e)=some (j,u) := hExec
    simp only [samplingExecDecompositionRoots,hWalk,hTest,Bool.false_eq_true,if_false,hExec',
      List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact hCurrent
    have ha' : a∈samplingExecDecompositionRoots rows cols qA qb n z (t-μ) := by
      rw [hRem]
      exact ha
    have hPos1 : t-μ≤1 := by
      have H : 0≤μ := mul_nonneg ht.le (div_nonneg hu.le hDD.le)
      linarith
    obtain ⟨ht',ht1',hx',C,T',W',hC,hCap,hT',hW'⟩ :=
      ih z (t-μ) (T*h-Cs*k) (D*h) (fun e=>h*W e-k*Y e) hZ hFuel' hPos hPos1
        (mul_pos hD hh) (Hμ.symm ▸ hNewT) (fun e=>by rw [HRes,Hμ]; exact hNewW e) a ha'
    refine ⟨ht',ht1',hx',C,T',W',hC,hCap.trans ?_,hT',hW'⟩
    change (D*h)*B^(r z)≤D*B^(r x)
    calc
      _ = D*(h*B^(r z)) := by ring
      _ ≤ D*(B*B^(r z)) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact mul_le_mul_of_nonneg_right (hHC.trans hCB) (by positivity)
      _ = D*B^(r z+1) := by rw [pow_succ,mul_comm (B^(r z)) B]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hD.le

#print axioms sampling_exec_decomposition_roots_grid
end FKS
