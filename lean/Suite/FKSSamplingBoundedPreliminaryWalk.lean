import Suite.FKSSamplingBoundedPreliminaryStep

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- The preliminary null steps inside the current face end at a basic point.
The denominator growth uses at most one bounded integer factor per
increase in the active row rank. -/
theorem sampling_bounded_preliminary_walk (A : I → E → ℤ) (b : I → ℤ)
    (hA : ∀ i e, |A i e| ≤ 1) (x : E → ℚ) (X : E → ℤ) (D : ℤ) (hD : 0<D)
    (hX : ∀ e,x e=(X e:ℚ)/(D:ℚ))
    (hBounds : ∀ y ∈ samplingRealPolytope (fun i e => (A i e : ℚ)) (fun i => (b i : ℚ)),
       ∀ e, 0 ≤ y e ∧ y e ≤ 1) :
    let qA : I → E → ℚ := fun i e => A i e
    let qb : I → ℚ := fun i => b i
    let F : ℤ := max 1 ((Fintype.card E : ℤ)*(((2*Fintype.card E+1)^Fintype.card E : ℕ):ℤ))
    (∀ i, samplingRowValue qA x i ≤ qb i) →
    ∃ (y : E → ℚ) (Y : E → ℤ) (C : ℤ),
      0<C ∧ C≤D*F^(Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)) ∧
      (∀ e,y e=(Y e:ℚ)/(C:ℚ)) ∧
      (fun e=>(y e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ ∧
      samplingTightRows qA qb x ⊆ samplingTightRows qA qb y := by
  classical
  intro qA qb F hx
  let m := Fintype.card E
  let rankRem (u : E → ℚ) := m - Module.finrank ℚ (samplingTightRowSpan qA qb u)
  have hF : 1 ≤ F := le_max_left _ _
  let Goal (n : ℕ) := ∀ (u : E → ℚ) (U : E → ℤ) (d : ℤ),
    rankRem u = n → 0 < d → (∀ e,u e=(U e:ℚ)/(d:ℚ)) →
    (∀ i,samplingRowValue qA u i≤qb i) →
    ∃ (y : E→ℚ) (Y : E→ℤ) (c : ℤ),0<c ∧ c≤d*F^n ∧
      (∀ e,y e=(Y e:ℚ)/(c:ℚ)) ∧
      (fun e=>(y e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ ∧
      samplingTightRows qA qb u⊆samplingTightRows qA qb y
  have HG (n : ℕ) : Goal n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u U d hn hd hU hu
      by_cases hb : (fun e=>(u e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ
      · exact ⟨u,U,d,hd,le_mul_of_one_le_right hd.le (one_le_pow₀ hF),hU,hb,Finset.Subset.rfl⟩
      obtain ⟨z,Z,p,hp,hPM,hZ,hz,hSub,hIncrease⟩ :=
        sampling_bounded_preliminary_step A b hA u U d hd hU hBounds hu hb
      have hpF : p≤F := hPM.trans (le_max_right _ _)
      have hm : rankRem z < n := by
        have ha : Module.finrank ℚ (samplingTightRowSpan qA qb u) < Module.finrank ℚ (samplingTightRowSpan qA qb z) :=
          Submodule.finrank_lt_finrank_of_lt hIncrease
        have hb : Module.finrank ℚ (samplingTightRowSpan qA qb z)≤m := by
          simpa only [m,Module.finrank_fintype_fun_eq_card] using
            Submodule.finrank_le (samplingTightRowSpan qA qb z)
        unfold rankRem at hn ⊢
        omega
      obtain ⟨y,Y,c,hc,hBd,hYC,hBasic,hS⟩ :=
        ih _ hm z Z (d*p) rfl (mul_pos hd hp) hZ hz
      refine ⟨y,Y,c,hc,hBd.trans ?_,hYC,hBasic,hSub.trans hS⟩
      calc
        _ ≤ (d*F)*F^(rankRem z) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpF hd.le) (by positivity)
        _ = d*F^(rankRem z+1) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF (by omega)) hd.le
  exact HG _ x X D rfl hD hX hx

#print axioms sampling_bounded_preliminary_walk
end
end FKS
