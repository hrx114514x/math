import Suite.FKSSamplingMassDenominator
import Suite.FKSSamplingRationalFaceDimension

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

private theorem extend_denominator (q : ℚ) (a d c : ℤ) (hc : 0<c)
    (h : q=(a:ℚ)/(d:ℚ)) : q=((a*c:ℤ):ℚ)/((d*c:ℤ):ℚ) := by
  rw [h]
  push_cast
  have HH : (c:ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  exact (mul_div_mul_right _ _ HH).symm

/-- Global exact mass-denominator bound. Each extraction adds an independent
tight row and multiplies the common mass denominator by at most B. -/
theorem sampling_mass_decomposition_denominator (A : I → E → ℤ) (b : I → ℤ)
    (B : ℤ) (hB : 1 ≤ B) :
    let qA : I → E → ℚ := fun i e=>A i e
    let qb : I → ℚ := fun i=>b i
    (∀ y ∈ samplingRealPolytope qA qb, ∀ e, 0 ≤ y e ∧ y e ≤ 1) →
    (∀ y ∈ samplingRealPolytope qA qb, ∀ i, (qb i:ℝ)-1≤samplingRealRowValue qA y i) →
    (∀ y : E→ℚ, (fun e=>(y e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ →
       ∃ (C : ℤ) (Y : E→ℤ), 0<C ∧ C≤B ∧ ∀ e,y e=(Y e:ℚ)/(C:ℚ)) →
    ∀ (x : E→ℚ) (t : ℚ) (T D : ℤ) (W : E→ℤ),
      (∀ i,samplingRowValue qA x i≤qb i) →
      0<t → 0<D → t=(T:ℚ)/(D:ℚ) →
      (∀ e,t*x e=(W e:ℚ)/(D:ℚ)) →
      ∃ (L : List ((E→ℚ)×ℚ)) (C : ℤ),
        (∀ a∈L,0<a.2 ∧ (fun e=>(a.1 e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ ∧
          ∃ p : ℤ,a.2=(p:ℚ)/((D*C:ℤ):ℚ)) ∧
        0<C ∧ C≤B^(Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)) ∧
        (L.map Prod.snd).sum=t ∧
        L.length≤Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)+1 ∧
        ∀ e,samplingRationalAtomMean L e=t*x e := by
  classical
  intro qA qb hBounds hWidth hDen
  let m := Fintype.card E
  let r (u : E→ℚ) := m-Module.finrank ℚ (samplingTightRowSpan qA qb u)
  let G (n : ℕ) := ∀ (x : E→ℚ) (t : ℚ) (T D : ℤ) (W : E→ℤ),
      r x=n → (∀ i,samplingRowValue qA x i≤qb i) →
      0<t → 0<D → t=(T:ℚ)/(D:ℚ) →
      (∀ e,t*x e=(W e:ℚ)/(D:ℚ)) →
      ∃ (L : List ((E→ℚ)×ℚ)) (C : ℤ),
        (∀ a∈L,0<a.2 ∧ (fun e=>(a.1 e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ ∧
          ∃ p : ℤ,a.2=(p:ℚ)/((D*C:ℤ):ℚ)) ∧
        0<C ∧ C≤B^n ∧ (L.map Prod.snd).sum=t ∧ L.length≤n+1 ∧
        ∀ e,samplingRationalAtomMean L e=t*x e
  have HG (n : ℕ) : G n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x t T D W hn hx ht hD hT hW
      obtain ⟨y,hy,hY,hSub⟩ := sampling_rational_extreme_in_tight_face qA qb hBounds x hx
      by_cases hSame : x=y
      · subst y
        refine ⟨[(x,t)],1,?_,by decide,one_le_pow₀ hB,by simp,by simp,?_⟩
        · intro a ha
          have H : a=(x,t) := by simpa using ha
          subst a
          exact ⟨ht,hy,T,by simpa using hT⟩
        · intro e
          simp [samplingRationalAtomMean]
      obtain ⟨z,i,α,γ,hα,hγ,hαγ,hαeq,_,hI,hZ,hIncrease,hEq⟩ :=
        sampling_extract_extreme_opposite_rank_boundary qA qb hBounds x y hx hY hSub hSame
      obtain ⟨Cs,Y,hCs,hCB,hYC⟩ := hDen y hy
      let μ := t*α
      let h := b i*Cs-∑ e,A i e*Y e
      let k := b i*T-∑ e,A i e*W e
      have Hμ : μ=((b i:ℚ)*t-samplingRowValue qA (fun e=>t*x e) i)/
          ((b i:ℚ)-samplingRowValue qA y i) := by
        unfold μ
        rw [hαeq,sampling_rational_row_smul]
        change _ = (qb i*t-t*samplingRowValue qA x i)/_
        ring
      have hWidth' : (b i:ℚ)-1≤samplingRowValue qA y i := by
        have H := hWidth _ hy.1 i
        rw [← sampling_cast_row_value] at H
        have HH : (qb i-1:ℚ)≤samplingRowValue qA y i := by exact_mod_cast H
        exact HH
      obtain ⟨hh,hHC,hMu,hNewT,hNewW⟩ :=
        sampling_mass_denominator_one_factor A b t (fun e=>t*x e) y T D Cs W Y hD hCs
          hT hW hYC i hI hWidth'
      have hm : r z<n := by
        have ha := Submodule.finrank_lt_finrank_of_lt hIncrease
        have hb : Module.finrank ℚ (samplingTightRowSpan qA qb z)≤m := by
          simpa only [m,Module.finrank_fintype_fun_eq_card] using
            Submodule.finrank_le (samplingTightRowSpan qA qb z)
        unfold r at hn ⊢
        omega
      have hRemain : t-μ=t*γ := by
        unfold μ
        have hG : γ=1-α := by linarith only [hαγ]
        rw [hG]
        ring
      have hRes (e : E) : (t-μ)*z e=t*x e-μ*y e := by
        rw [hRemain,hEq]
        unfold μ
        ring
      have hp : 0<μ := mul_pos ht hα
      have hNewPos : 0<t-μ := hRemain ▸ mul_pos ht hγ
      obtain ⟨L,K,hL,hK,hKB,hSum,hLen,hMean⟩ := ih _ hm z (t-μ) (T*h-Cs*k) (D*h)
        (fun e=>h*W e-k*Y e) rfl hZ hNewPos (mul_pos hD hh)
        (Hμ.symm ▸ hNewT) (fun e=>by rw [hRes,Hμ]; exact hNewW e)
      refine ⟨(y,μ)::L,h*K,?_,mul_pos hh hK,?_,?_,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with HE|HE
        · subst a
          refine ⟨hp,hy,Cs*k*K,?_⟩
          rw [← mul_assoc]
          exact extend_denominator μ (Cs*k) (D*h) K hK (Hμ.symm ▸ hMu)
        · obtain ⟨ha,hb,p,hp⟩ := hL a HE
          exact ⟨ha,hb,p,by rwa [← mul_assoc]⟩
      · calc
          _ ≤ B*B^(r z) := mul_le_mul (hHC.trans hCB) hKB hK.le (by positivity)
          _ = B^(r z+1) := by rw [pow_succ,mul_comm]
          _ ≤ _ := pow_le_pow_right₀ hB (by omega)
      · simp only [List.map_cons,List.sum_cons,Prod.snd,hSum]
        ring
      · simp only [List.length_cons]
        omega
      · intro e
        simp only [samplingRationalAtomMean,List.map_cons,List.sum_cons]
        change μ*y e+samplingRationalAtomMean L e=t*x e
        rw [hMean,hRes]
        ring
  intro x t T D W hx ht hD hT hW
  exact HG _ x t T D W rfl hx ht hD hT hW

#print axioms sampling_mass_decomposition_denominator
end
end FKS
