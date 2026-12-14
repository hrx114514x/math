import Suite.MatroidV22PrivateClippedRounding
import Suite.MatroidV22PrivateRainbowSurvival

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V G C : Type} [Fintype V] [Fintype C] [Fintype G]
  [DecidableEq V] [DecidableEq G] [DecidableEq C]

/-- Once each surviving owner's deficit passes the §4 budget test, exact
rounding gives a positive surviving mass for all groups simultaneously
in the actual supplied residual rank polytope (which may have loops). -/
theorem private_round_after_clip_positive_groups
    (r : Finset V → ℕ) (h0 : r ∅=0) (hc : ∀ S,r S≤S.card)
    (hm : ∀ ⦃A B⦄,A⊆B → r A≤r B)
    (hs : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (rc : C → Finset V → ℕ) (color : V → C) (h0c : ∀ c,rc c ∅=0)
    (hSplit : ∀ T,r T=∑ c,rc c (T.filter (fun e => color e=c)))
    (A : G → Finset E) (ed : E → Finset V) (x : E → ℝ)
    (gvars : G → Finset V) (owner : V → Option G)
    (hOwn : ∀ g v,v∈gvars g ↔ owner v=some g)
    (hGroup : ∀ g a,a∈A g → ed a⊆gvars g)
    (hw : ∀ g a,a∈A g → 0≤x a)
    (hColor : ∀ g a,a∈A g → Set.InjOn color (↑(ed a) : Set V))
    (hLoad : ∀ g v,rankLoad x ((A g).filter (fun a => v∈ed a))≤1)
    (hSQ : ∀ v,(∑ u : V,(privateActualPairMass A ed x owner v u)^2)≤2)
    (p q : V → ℝ) (hq0 : ∀ v,0≤q v) (hp1 : ∀ v,p v≤1)
    (hClip : ∀ v,q v≤p v) (hq : ∀ T,rankLoad q T≤r T)
    (d : ℝ) (hd : 100000≤d) (η W Λ : G → ℝ)
    (hW : ∀ g,W g=d-η g) (hη : ∀ g,0≤η g ∧ η g≤1/100)
    (hΛ0 : ∀ g,0≤Λ g) (hΛ : ∀ g,Λ g≤2*((d+1)*η g+1))
    (hF : ∀ g,W g-3*Λ g≤∑ a∈A g,x a*(∏ v∈ed a,p v))
    (hPen : ∀ g,(∑ v∈gvars g,(1-(p v)^2))≤4*Λ g)
    (hD : ∀ g,(∑ v∈gvars g,(p v-q v))≤3*(d+1)/5) :
    ∃ Y : V → ℝ, (∀ v,Y v=0 ∨ Y v=1) ∧ (∀ T,rankLoad Y T≤r T) ∧
      ∀ g,0<rankLoad x ((A g).filter (fun a => ∀ v∈ed a,Y v=1)) := by
  classical
  obtain ⟨Y,hInt,hY,hRound⟩ := private_simultaneous_rounding_exact r h0 hc hm hs rc color h0c hSplit
    A ed x gvars owner hOwn hGroup hw hColor hLoad (1/16) 2 (by norm_num) (by norm_num) hSQ q hq0 hq
  refine ⟨Y,hInt,hY,fun g => ?_⟩
  let D := ∑ v∈gvars g,(p v-q v)
  let mass := ∑ a∈A g,x a*(∏ v∈ed a,Y v)
  have hR : (⌈12*(1+2*(2:ℝ)/(1/16)^2)⌉₊:ℕ)=12300 := by norm_num
  have hFinal := hRound g
  rw [hR,show (((12300:ℕ):ℝ))=(12300:ℝ) by norm_num] at hFinal
  have hB := private_clipped_group_rounding_budget (A g) ed x (gvars g) (hGroup g)
    (hw g) (hLoad g) p q hq0 hp1 hClip (1/16) 12300 mass (by norm_num) hFinal
  dsimp only at hB
  have hPos := private_clipped_mass_positive d (W g) (η g) (Λ g) D hd (hW g) (hη g) (hΛ g) (hD g)
  change _-_-(1+4*(1/16))*D-12300≤mass at hB
  have hh : 0<mass := by linarith only [hB,hF g,hPen g,hΛ0 g,hPos]
  have hOut : mass=rankLoad x ((A g).filter (fun a => ∀ v∈ed a,Y v=1)) := by
    convert private_integral_monomial_mass_as_survival (A g) ed x Y hInt using 2
    ext a
    simp
  rwa [← hOut]

#print axioms private_round_after_clip_positive_groups
end
end MatroidBounds
