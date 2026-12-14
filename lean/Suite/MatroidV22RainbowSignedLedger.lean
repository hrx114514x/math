import Suite.MatroidV10SparsePressureAccounting

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E Ω : Type} [Fintype E] [Fintype Ω] [DecidableEq E]

/-- The signed normalized expectation in rainbow §4. This is conditional
on the actual per-realization group-mass charge, not a claim that the
preceding wide-family construction has been formalized. -/
theorem sparse_rainbow_signed_charge
    (x : E→ℝ) (hx : ∀ e,0≤x e) (d H τ : ℝ)
    (hd : 1<d) (hτ : 0<τ)
    (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω,μ o=1)
    (S P : Ω→Finset E) (hP : ∀ o,P o⊆S o)
    (hMarg : ∀ e,(∑ o∈Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ)
    (hSq : (∑ e : E,x e^2)≤rankLoad x Finset.univ/d)
    (D loss : Ω→ℝ)
    (hPoint : ∀ o,rankLoad x Finset.univ≤(d+1)*(P o).card-d*rankLoad x (P o)+
      d*((S o\P o).card:ℝ)+d/(d-1)*rankLoad (fun e => x e-1/d) (S o\P o)+
      d/(d-1)*((D o+loss o)/(d+1-4*H))) :
    (τ-d)*rankLoad x Finset.univ≤
      sparseBrackets τ μ (fun o => (P o).card)+
      sparseBrackets τ μ (fun o => (P o).card)/(d-1)+
      d/(d-1)*sparseBrackets τ μ (fun o => (D o+loss o)/(d+1-4*H)) := by
  classical
  let X := rankLoad x Finset.univ
  let f := sparseBrackets τ μ
  let b (o : Ω) : ℝ := (P o).card
  let t (o : Ω) := rankLoad (fun e => x e-1/d) (S o)
  let w (o : Ω) := rankLoad (fun e => x e-1/d) (S o\P o)
  let u (o : Ω) := (D o+loss o)/(d+1-4*H)
  let a := d/(d-1)
  have ha : 0≤a := div_nonneg (by linarith) (by linarith)
  have ht : f t≤0 := by
    have hh := sparse_normalized_selector_score τ hτ.ne' x (fun e => x e-1/d) μ S hMarg Finset.univ
    simp only [Finset.inter_univ] at hh
    change f t=∑ e : E,x e*(x e-1/d) at hh
    rw [hh]
    simp only [mul_sub,Finset.sum_sub_distrib,← pow_two,← Finset.sum_mul,mul_one_div]
    exact sub_nonpos.mpr (by simpa only [rankLoad,Finset.sum_div] using hSq)
  have hE (o : Ω) : w o≤t o+(1/d)*b o := by
    have h := Finset.sum_sdiff (f := fun e => x e-1/d) (hP o)
    change w o+(∑ e∈P o,(x e-1/d))=t o at h
    have hnn : 0≤∑ e∈P o,x e := Finset.sum_nonneg (fun e _ => hx e)
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm ((P o).card:ℝ)] at h
    change w o+((∑ e∈P o,x e)-(1/d)*b o)=t o at h
    linarith only [h,hnn]
  have hw : f w≤(1/d)*f b := by
    have h := sparseBrackets_mono τ hτ.le μ hμ w (fun o => t o+(1/d)*b o) hE
    rw [sparseBrackets_add,sparseBrackets_mul] at h
    exact h.trans (add_le_of_nonpos_left ht)
  have hCard : f (fun o => (S o).card)=X := by
    have h := sparse_normalized_selector_score τ hτ.ne' x (fun _ => 1) μ S hMarg Finset.univ
    simpa [rankLoad,Finset.sum_const] using h
  have hPoint' (o : Ω) : X≤d*((S o).card:ℝ)+b o+a*w o+a*u o := by
    have h := hPoint o
    have hC := Finset.card_sdiff_add_card_eq_card (hP o)
    have hC' : ((S o\P o).card:ℝ)+b o=(S o).card := by dsimp [b]; exact_mod_cast hC
    have hN : 0≤d*rankLoad x (P o) := mul_nonneg (by linarith)
      (Finset.sum_nonneg (fun e _ => hx e))
    change X≤(d+1)*b o-d*rankLoad x (P o)+d*((S o\P o).card:ℝ)+a*w o+a*u o at h
    calc
      X ≤ (d+1)*b o-d*rankLoad x (P o)+d*((S o\P o).card:ℝ)+a*w o+a*u o := h
      _ ≤ (d+1)*b o+d*((S o\P o).card:ℝ)+a*w o+a*u o := by linarith only [hN]
      _ = _ := by rw [← hC']; ring
  have h := sparseBrackets_mono τ hτ.le μ hμ (fun _ => X)
    (fun o => d*((S o).card:ℝ)+b o+a*w o+a*u o) hPoint'
  simp only [sparseBrackets_const τ X μ hμ1,sparseBrackets_add,sparseBrackets_mul,hCard] at h
  have hW := mul_le_mul_of_nonneg_left hw ha
  have hComm : a*((1/d)*f b)=f b/(d-1) := by
    dsimp [a]
    field_simp [show d≠0 by linarith,show d-1≠0 by linarith] <;> ring
  rw [hComm] at hW
  change (τ-d)*X≤f b+f b/(d-1)+a*f u
  have hdX : (τ-d)*X=τ*X-d*X := by ring
  rw [hdX]
  change sparseBrackets τ μ (fun o => ((S o).card:ℝ))=X at hCard
  rw [hCard] at h
  change τ*X≤d*X+f b+a*f w+a*f u at h
  linarith only [hW,h]

#print axioms sparse_rainbow_signed_charge
end
end MatroidBounds
