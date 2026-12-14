import Suite.MatroidV22RigidityAllRanks
import Suite.MatroidV22SparseExactLoops

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Enlarging an already proved dilation preserves the exact law
inclusion, by adding probability to the empty independent set. -/
theorem sparse_law_hull_larger_dilation
    (valid : Finset E→Prop) (hEmpty : valid ∅)
    (a b : ℝ) (ha : 0<a) (hab : a≤b) (x : E→ℝ)
    (hx : (fun e => x e/a)∈Critical.LawHull valid) :
    (fun e => x e/b)∈Critical.LawHull valid := by
  have hb : 0<b := ha.trans_le hab
  have hZero : (0 : E→ℝ)∈Critical.LawHull valid := by
    have h := Critical.real_indicator_mem_hull valid ∅ hEmpty
    convert h using 1 <;> ext e <;> simp [Critical.realIndicator]
  let t := a/b
  have ht : 0≤t := div_nonneg ha.le hb.le
  have h1 : 0≤1-t := sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by simpa using hab))
  have hMix := Critical.lawHull_convex valid hx hZero ht h1 (show t+(1-t)=1 by ring)
  convert hMix using 1
  funext e
  change x e/b = (a/b)*(x e/a)+(1-a/b)*0
  field_simp <;> ring

variable {C B : Type} [Fintype C] [Nonempty C]

/-- Both early asymptotic manuscripts' numerical conclusions follow
from the subsequently verified half-coefficient theorem, with the
stronger explicit remainder 5/k². This does not claim their earlier
proofs are formalized line by line. -/
theorem matroid_early_asymptotic_bounds
    (r : C→Finset E→ℕ)
    (h0 : ∀ c,r c ∅=0) (hCard : ∀ c S,r c S≤S.card)
    (hm : ∀ c,∀ ⦃S T⦄,S⊆T → r c S≤r c T)
    (hs : ∀ c S T,r c (S∪T)+r c (S∩T)≤r c S+r c T)
    (hk : 4≤Fintype.card C) (x : E→ℝ) (hx : x∈commonRankSet r) :
    let k := (Fintype.card C:ℝ)
    let γ₁ := (1+2*Real.sqrt 2)/7
    let γ₂ := (4*Real.sqrt 2-2)/7
    (fun e => x e/(k-1+γ₁/k+5/k^2))∈Critical.LawHull (commonRankIndependent r) ∧
    (fun e => x e/(k-1+γ₂/k+5/k^2))∈Critical.LawHull (commonRankIndependent r) := by
  classical
  dsimp only
  let k := (Fintype.card C:ℝ)
  have hk' : 4≤k := by dsimp [k]; exact_mod_cast hk
  have hk0 : 0<k := by linarith
  have hsqrt : (7:ℝ)/5≤Real.sqrt 2 := by
    have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hn := Real.sqrt_nonneg (2:ℝ)
    apply le_of_not_gt
    intro h
    nlinarith only [hh,hn,h,mul_nonneg hn (show 0≤7/5-Real.sqrt 2 by linarith)]
  have hC₁ : (1:ℝ)/2≤(1+2*Real.sqrt 2)/7 := by linarith
  have hC₂ : (1:ℝ)/2≤(4*Real.sqrt 2-2)/7 := by linarith
  have hI := original_rigidity_matroid_bound_all_ranks r h0 hCard hm hs hk x hx
  have hB (γ : ℝ) (hγ : (1:ℝ)/2≤γ) : originalRigidityFactor k≤k-1+γ/k+5/k^2 := by
    have h := div_le_div_of_nonneg_right hγ hk0.le
    unfold originalRigidityFactor
    rw [show (1:ℝ)/(2*k)=(1/2)/k by ring]
    linarith only [h]
  exact ⟨sparse_law_hull_larger_dilation _ (fun c => by simp [h0]) _ _
      (originalRigidityFactor_pos k hk') (hB _ hC₁) x hI,
    sparse_law_hull_larger_dilation _ (fun c => by simp [h0]) _ _
      (originalRigidityFactor_pos k hk') (hB _ hC₂) x hI⟩

variable [Fintype B] [DecidableEq B] [DecidableEq C]

/-- The earlier square-root exception range follows from the stronger
exact sparse theorem at a concrete eventual threshold. -/
theorem matroid_sqrt_sparse_exception_exact
    (r : C→Finset E→ℕ)
    (hr0 : ∀ c,r c ∅=0) (hrC : ∀ c S,r c S≤S.card)
    (hrM : ∀ c,∀ ⦃A T⦄,A⊆T → r c A≤r c T)
    (hrS : ∀ c A T,r c (A∪T)+r c (A∩T)≤r c A+r c T)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p T,loc p T≤T.card)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1)
    (hExc : ∀ a : E,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬sparseActualOrdinary part loc p)).card:ℝ)≤Real.sqrt (Fintype.card C:ℝ)/100) :
    ∀ x∈commonRankSet r,(fun a => x a/(d:ℝ))∈Critical.LawHull (commonRankIndependent r) := by
  classical
  apply exact_sparse_original_rank_inclusion r hr0 hrC hrM hrS part loc hR h0 hm hs hc d hd hK
  intro a
  apply (hExc a).trans
  let k := (Fintype.card C:ℝ)
  have hk : (10^10:ℝ)≤k := by dsimp [k]; exact_mod_cast (hK.symm ▸ hd)
  have hh := Real.sq_sqrt (show 0≤k by linarith)
  have hr : 10*Real.sqrt k≤k := by
    have hn := Real.sqrt_nonneg k
    have h10 : 10≤Real.sqrt k := by
      apply le_of_not_gt
      intro h
      nlinarith only [h,hn,hh,hk,mul_nonneg hn (show 0≤10-Real.sqrt k by linarith)]
    nlinarith only [hh,mul_nonneg hn (sub_nonneg.mpr h10)]
  change Real.sqrt k/100≤k/1000
  linarith

#print axioms sparse_law_hull_larger_dilation
#print axioms matroid_early_asymptotic_bounds
#print axioms matroid_sqrt_sparse_exception_exact
end
end MatroidBounds
