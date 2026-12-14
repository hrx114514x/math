import Suite.MatroidV22PrivateTwoContactClip
import Suite.MatroidV22PrivateContractionRoundJoin

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C G : Type} [Fintype E] [Fintype V] [Fintype C] [Fintype G]
  [DecidableEq E] [DecidableEq V] [DecidableEq C] [DecidableEq G] [Nonempty C]

/-- Two-label §4 insertion theorem in the already-built private slot
representation. This composes the full literal clipping and rounding
decisions, not an independent transversal existence hypothesis. -/
theorem private_two_contact_insert_from_private_slots
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (slot : C → E → V) (rep : C → V → E) (color : V → C)
    (hSlotColor : ∀ c a,color (slot c a)=c)
    (hPar : ∀ c a,r c {a,rep c (slot c a)}≤1)
    (e f : E) (hef : e≠f) (hCompat : ∀ c,r c {e,f}=2)
    (y : V → ℝ) (hy : ∀ v,0≤y v) (hy1 : ∀ v,y v≤1)
    (hFeas : ∀ c S,(∀ v∈S,color v=c) → rankLoad y S≤r c (S.image (rep c)))
    (Ignored : Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ a,0≤x a)
    (Own : Finset V) (p : V → ℝ)
    (hP : ∀ v,p v=rankLoad x (Ignored.filter (fun a => v∈ed a))) (hp : ∀ v,p v≤1)
    (hOwn : ∀ v∈Own,y v=p v) (hAll : ∀ v,1/2<p v → v∈Own)
    (hMeet : ∀ a∈Ignored,∀ b∈({e,f}:Finset E),
      ∃ v∈ed a,r (color v) {b,rep (color v) v}≤1)
    (d η₀ : ℝ) (hd : 100000≤d) (hη₀ : 0≤η₀ ∧ η₀≤1/100)
    (hCard : (Fintype.card C:ℝ)=d+1) (hW₀ : rankLoad x Ignored=d-η₀)
    (hΛ₀ : (∑ a∈Ignored,x a*(∑ v∈ed a,(1-p v)))≤((d+1)/d)*(rankLoad x Ignored*η₀+1))
    (A : G → Finset E) (hSlot : ∀ c a,slot c a∈ed a)
    (gvars : G → Finset V) (owner : V → Option G)
    (hOwnGroup : ∀ g v,v∈gvars g ↔ owner v=some g)
    (hClear : ∀ g,Disjoint (gvars g) Own)
    (hGroup : ∀ g a,a∈A g → ed a⊆gvars g)
    (hColor : ∀ g a,a∈A g → Set.InjOn color (↑(ed a) : Set V))
    (hLoad : ∀ g v,rankLoad x ((A g).filter (fun a => v∈ed a))≤1)
    (hSQ : ∀ v,(∑ u : V,(privateActualPairMass A ed x owner v u)^2)≤2)
    (η W Λ : G → ℝ)
    (hW : ∀ g,W g=d-η g) (hη : ∀ g,0≤η g ∧ η g≤1/100)
    (hΛnz : ∀ g,0≤Λ g) (hΛ : ∀ g,Λ g≤2*((d+1)*η g+1))
    (hF : ∀ g,W g-3*Λ g≤∑ a∈A g,x a*(∏ v∈ed a,y v))
    (hPen : ∀ g,(∑ v∈gvars g,(1-(y v)^2))≤4*Λ g) :
    ∃ choice : G → E, Function.Injective choice ∧ (∀ g,choice g∈A g ∧ choice g∉({e,f}:Finset E)) ∧
      ∀ c,r c ((Finset.univ.image choice)∪{e,f})=((Finset.univ.image choice)∪{e,f}).card := by
  classical
  obtain ⟨z,hz,hR,hCaps⟩ := private_two_contact_actual_clip_caps r hr rep color e f hCompat
    y hy hFeas Ignored ed x (fun a _ => hx a) Own p hP hp hOwn hAll hMeet d η₀ hd hη₀ hCard hW₀ hΛ₀
  have hJ (c : C) : r c {e,f}=({e,f}:Finset E).card := by
    rw [hCompat c,Finset.card_insert_of_not_mem (by simp [hef]),Finset.card_singleton]
  exact private_round_join_prescribed_when_caps r hr slot rep color hSlotColor hPar {e,f} hJ A ed x hSlot
    gvars owner hOwnGroup hGroup (fun _ a _ => hx a) hColor hLoad hSQ y z
    (fun v => (hz v).1) hy1 (fun v => (hz v).2) hR d hd η W Λ hW hη hΛnz hΛ hF hPen
    (fun g => hCaps (gvars g) (fun v hv => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,(Finset.disjoint_left.mp (hClear g)) hv⟩))

#print axioms private_two_contact_insert_from_private_slots
end
end MatroidBounds
