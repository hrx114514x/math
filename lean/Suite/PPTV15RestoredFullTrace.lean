import Suite.PPTV15RestoredExactProjectors
import Suite.PPTV15CombinedSpanTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
variable [DecidableEq A] [DecidableEq B] [DecidableEq J]

def restoredBasisSpaces (D L : Submodule ℂ (A→ℂ)) (U : I→Submodule ℂ (A→ℂ))
    (k : ℕ) (i : Option (Option (Fin k×I))) : Submodule ℂ (Tensor (Fin k) A) :=
  match i with
  | none => productWordSpan (fun _ : Fin k => L)
  | some none => productWordSpan (fun _ : Fin k => D)
  | some (some (j,h)) => productWordSpan (fun x : Fin k => if x=j then U h else if x.val<j.val then D else L)

def restoredBasisProj (D L : Matrix A A ℂ) (U : I→Matrix A A ℂ)
    (k : ℕ) (i : Option (Option (Fin k×I))) : Matrix (Fin k→A) (Fin k→A) ℂ :=
  match i with
  | none => tensorProductMatrix (fun _ : Fin k => L)
  | some none => tensorProductMatrix (fun _ : Fin k => D)
  | some (some (j,h)) => tensorProductMatrix (restoredProjectorFactors D L j (U h))

theorem restoredBasisProj_facts (D L : Submodule ℂ (A→ℂ)) (U : I→Submodule ℂ (A→ℂ))
    (Pd Pl : Matrix A A ℂ) (Pu : I→Matrix A A ℂ)
    (hd : Pd.IsHermitian) (hdi : Pd*Pd=Pd) (hl : Pl.IsHermitian) (hli : Pl*Pl=Pl)
    (hu : ∀ h,(Pu h).IsHermitian) (hui : ∀ h,Pu h*Pu h=Pu h)
    (fd : ∀ v,Pd*ᵥv=v ↔ v∈D) (fl : ∀ v,Pl*ᵥv=v ↔ v∈L)
    (fu : ∀ h v,Pu h*ᵥv=v ↔ v∈U h) (k : ℕ) (i : Option (Option (Fin k×I))) :
    let P := restoredBasisProj Pd Pl Pu k i
    P.IsHermitian ∧ P*P=P ∧ ∀ v,P*ᵥv=v ↔ v∈restoredBasisSpaces D L U k i := by
  classical
  cases i with
  | none =>
    have h := bob_tensor_projector (fun _ : Fin k => Pl) (fun _ => hl) (fun _ => hli)
    exact ⟨h.1,h.2.1,fun v => tensorProductMatrix_fixes_wordSpan _ _ (fun _ => fl) (fun _ => hli) v⟩
  | some i =>
    cases i with
    | none =>
      have h := bob_tensor_projector (fun _ : Fin k => Pd) (fun _ => hd) (fun _ => hdi)
      exact ⟨h.1,h.2.1,fun v => tensorProductMatrix_fixes_wordSpan _ _ (fun _ => fd) (fun _ => hdi) v⟩
    | some x =>
      rcases x with ⟨j,h⟩
      let F := restoredProjectorFactors Pd Pl j (Pu h)
      let V (i : Fin k) := if i=j then U h else if i.val<j.val then D else L
      have hh (i : Fin k) : (F i).IsHermitian := by unfold F restoredProjectorFactors; split_ifs <;> first | exact hu h | assumption
      have hi (i : Fin k) : F i*F i=F i := by unfold F restoredProjectorFactors; split_ifs <;> first | exact hui h | assumption
      have hf (i : Fin k) (v : A→ℂ) : F i*ᵥv=v ↔ v∈V i := by
        unfold F V restoredProjectorFactors
        split_ifs <;> first | exact fu h v | exact fd v | exact fl v
      have H := bob_tensor_projector F hh hi
      exact ⟨H.1,H.2.1,tensorProductMatrix_fixes_wordSpan V F hf hi⟩

theorem restored_basis_trace_uniform (Pd Pl : Matrix A A ℂ) (Pu : I→Matrix A A ℂ)
    (hd : Pd.PosSemidef) (hl : Pl.PosSemidef) (hu : ∀ i,(Pu i).PosSemidef)
    (hH : ∀ i,(Pu i).IsHermitian) (hI : ∀ i,Pu i*Pu i=Pu i)
    (k : ℕ) (t K H C : ℝ) (ht : 0<t) (ht1 : t≤1) (K0 : 0≤K) (H0 : 0≤H) (C0 : 0≤C)
    (X : Matrix (A×B) (A×B) ℂ) (hX : X.PosSemidef)
    (d : (Pd*bobMarginal X).trace.re≤K*t) (l : (Pl*bobMarginal X).trace.re≤H)
    (u : X.trace.re≤C/t^5) (i : Option (Option (Fin k×I))) :
    ((restoredBasisProj Pd Pl Pu k i)*bobMarginal (partyTensorPower fun _ : Fin k => X)).trace.re
      ≤ (K^k+H^k+(max K H)^(k-1)*C)/t^5 := by
  classical
  have t5 : t^5≤1 := pow_le_one₀ ht.le ht1
  have ep (v : ℝ) (h : 0≤v) : v≤v/t^5 := (le_div_iff₀ (pow_pos ht 5)).mpr (by nlinarith)
  have k0 : 0≤K^k := by positivity
  have h0 : 0≤H^k := by positivity
  have c0 : 0≤(max K H)^(k-1)*C := by positivity
  have fx : (bobMarginal X).PosSemidef := by
    rw [bobMarginal_eq_marginalL]
    exact LeanSuite.GlueV10.marginalL_psd hX
  cases i with
  | none =>
    dsimp only [restoredBasisProj]
    rw [trace_tensor_marginal_real _ _ (fun _ => hl) (fun _ => hX)]
    have e : (∏ _i : Fin k, (Pl*bobMarginal X).trace.re)≤H^k := by
      calc
        _ ≤ ∏ _i : Fin k,H := Finset.prod_le_prod (fun _ _ => psd_product_trace_re_nonneg _ _ hl fx) (fun _ _ => l)
        _ = _ := by simp
    exact e.trans ((ep _ (by positivity)).trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  | some i =>
    cases i with
    | none =>
      dsimp only [restoredBasisProj]
      rw [trace_tensor_marginal_real _ _ (fun _ => hd) (fun _ => hX)]
      have hh : (Pd*bobMarginal X).trace.re≤K := d.trans (by nlinarith)
      have e : (∏ _i : Fin k, (Pd*bobMarginal X).trace.re)≤K^k := by
        calc
          _ ≤ ∏ _i : Fin k,K := Finset.prod_le_prod (fun _ _ => psd_product_trace_re_nonneg _ _ hd fx) (fun _ _ => hh)
          _ = _ := by simp
      exact e.trans ((ep _ (by positivity)).trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    | some i =>
      have hu' : (Pu i.2*bobMarginal X).trace.re≤C/t^5 := by
        apply (projector_trace_le_trace _ _ (hH i.2) (hI i.2) fx).trans
        rw [bobMarginal_trace]
        exact u
      have hb := restored_lift_marginal_trace_bound Pd Pl (Pu i.2) i.1 X t K H C hd hl (hu i.2) hX
        ht ht1 K0 H0 C0 d l hu'
      apply hb.trans
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (pow_nonneg ht.le _)
      have e : 0≤K^k+H^k := by positivity
      linarith

#print axioms restoredBasisProj_facts
#print axioms restored_basis_trace_uniform
end
end LeanSuite.PPTSlot
