import Suite.MatroidV22PrivateSimultaneousRounding
import Suite.MatroidV10PrivateSimplification

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C G : Type} [DecidableEq E] [DecidableEq V] [DecidableEq G]

/-- Convert the integral polynomial output to the literal surviving
family. Zero and empty monomials are handled without special cases. -/
theorem private_integral_monomial_mass_as_survival
    (A : Finset E) (ed : E → Finset V) (x : E → ℝ)
    (y : V → ℝ) (hY : ∀ v,y v=0 ∨ y v=1) :
    (∑ a∈A,x a*(∏ v∈ed a,y v))=rankLoad x (A.filter (fun a => ∀ v∈ed a,y v=1)) := by
  classical
  rw [rankLoad,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∀ v∈ed a,y v=1
  · have h1 : (∏ v∈ed a,y v)=1 := Finset.prod_eq_one h
    rw [h1,mul_one,if_pos h]
  · push_neg at h
    obtain ⟨v,hv,hz⟩ := h
    have hy0 := (hY v).resolve_right hz
    have hz' : (∏ v∈ed a,y v)=0 := Finset.prod_eq_zero hv hy0
    rw [hz',mul_zero,if_neg]
    exact fun hn => hz (hn v hv)

/-- Independent chosen slots certify every rainbow choice at once,
because each slot has a unique owner and same-color duplicates
would force two distinct labels to share that owner. -/
theorem private_survivors_every_rainbow_independent
    (A : G → Finset E) (owner : V → G) (slot : C → E → V)
    (ed : E → Finset V) (Y : V → ℝ)
    (hAvail : ∀ c a,slot c a∈ed a) (hOwn : ∀ g a,a∈A g → ∀ v∈ed a,owner v=g)
    (r : C → Finset E → ℕ) (rSlots : C → Finset V → ℕ)
    (hPull : ∀ c S,r c S=rSlots c (S.image (slot c)))
    (hChosen : ∀ c B,(∀ v∈B,Y v=1) → rSlots c B=B.card)
    (choice : Finset E)
    (hChoices : ∀ e∈choice,∃ g,e∈(A g).filter (fun a => ∀ v∈ed a,Y v=1))
    (hRainbow : ∀ g,(choice∩A g).card≤1) :
    ∀ c,r c choice=choice.card := by
  classical
  intro c
  have hAvailY (e : E) (he : e∈choice) : Y (slot c e)=1 := by
    obtain ⟨g,hg⟩ := hChoices e he
    exact (Finset.mem_filter.mp hg).2 _ (hAvail c e)
  have hInj : Set.InjOn (slot c) (↑choice : Set E) := by
    intro e he f hf hEq
    have he' : e∈choice := he
    have hf' : f∈choice := hf
    obtain ⟨g,hg⟩ := hChoices e he'
    obtain ⟨g',hg'⟩ := hChoices f hf'
    have hEg := hOwn g e (Finset.mem_filter.mp hg).1 (slot c e) (hAvail c e)
    have hFg := hOwn g' f (Finset.mem_filter.mp hg').1 (slot c f) (hAvail c f)
    have hGG : g'=g := hFg.symm.trans (hEq ▸ hEg)
    rw [hGG] at hg'
    have hE : e∈choice∩A g := Finset.mem_inter.mpr ⟨he',(Finset.mem_filter.mp hg).1⟩
    have hF : f∈choice∩A g := Finset.mem_inter.mpr ⟨hf',(Finset.mem_filter.mp hg').1⟩
    have hCard := hRainbow g
    exact Finset.card_le_one.mp hCard _ hE _ hF
  rw [hPull,hChosen c _ (fun v hv => by
       obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
       exact hAvailY e he), Finset.card_image_of_injOn hInj]

#print axioms private_integral_monomial_mass_as_survival
#print axioms private_survivors_every_rainbow_independent
end
end MatroidBounds
