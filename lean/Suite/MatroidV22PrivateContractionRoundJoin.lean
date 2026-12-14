import Suite.MatroidV22PrivateResidualRank
import Suite.MatroidV22PrivateInsertAfterClip
import Suite.MatroidV22PrivateRoundAfterClip

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C G : Type} [Fintype E] [Fintype V] [Fintype C] [Fintype G]
  [DecidableEq E] [DecidableEq V] [DecidableEq C] [DecidableEq G] [Nonempty C]

/-- Combine actual original contracted ranks, the literal rounded
survivor masses, and a simultaneous independent choice. None of the
existential choices are assumed; only the local deficit bound is an
input and can be supplied separately by the two insertion budgets. -/
theorem private_round_join_prescribed_when_caps
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (slot : C → E → V) (rep : C → V → E) (color : V → C)
    (hSlotColor : ∀ c e,color (slot c e)=c)
    (hPar : ∀ c e,r c {e,rep c (slot c e)}≤1)
    (J : Finset E) (hJ : ∀ c,r c J=J.card)
    (A : G → Finset E) (ed : E → Finset V) (x : E → ℝ)
    (hSlot : ∀ c e,slot c e∈ed e)
    (gvars : G → Finset V) (owner : V → Option G)
    (hOwn : ∀ g v,v∈gvars g ↔ owner v=some g)
    (hGroup : ∀ g a,a∈A g → ed a⊆gvars g)
    (hw : ∀ g a,a∈A g → 0≤x a)
    (hColor : ∀ g a,a∈A g → Set.InjOn color (↑(ed a) : Set V))
    (hLoad : ∀ g v,rankLoad x ((A g).filter (fun a => v∈ed a))≤1)
    (hSQ : ∀ v,(∑ u : V,(privateActualPairMass A ed x owner v u)^2)≤2)
    (p q : V → ℝ) (hq0 : ∀ v,0≤q v) (hp1 : ∀ v,p v≤1)
    (hClip : ∀ v,q v≤p v)
    (hq : ∀ c S,(∀ v∈S,color v=c) →
      rankLoad q S≤finiteContractRank (r c) J (S.image (rep c)))
    (d : ℝ) (hd : 100000≤d) (η W Λ : G → ℝ)
    (hW : ∀ g,W g=d-η g) (hη : ∀ g,0≤η g ∧ η g≤1/100)
    (hΛ0 : ∀ g,0≤Λ g) (hΛ : ∀ g,Λ g≤2*((d+1)*η g+1))
    (hF : ∀ g,W g-3*Λ g≤∑ a∈A g,x a*(∏ v∈ed a,p v))
    (hPen : ∀ g,(∑ v∈gvars g,(1-(p v)^2))≤4*Λ g)
    (hD : ∀ g,(∑ v∈gvars g,(p v-q v))≤3*(d+1)/5) :
    ∃ choice : G → E, Function.Injective choice ∧
      (∀ g,choice g∈A g ∧ choice g∉J) ∧
      ∀ c,r c ((Finset.univ.image choice)∪J)=((Finset.univ.image choice)∪J).card := by
  classical
  let rc := privateResidualRank r rep J
  let R (S : Finset V) := ∑ c,rc c (S.filter (fun e => color e=c))
  obtain ⟨hR0,hRC,hRM,hRS⟩ := private_residual_direct_rank_weak_axioms r hr rep J color
  have hc0 (c : C) : rc c ∅=0 := (private_residual_rank_weak_axioms r hr rep J c).1
  have hQ (S : Finset V) : rankLoad q S≤R S := by
    rw [← sparse_direct_volume_partition color q S]
    unfold R
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum (fun c _ => hq c _ (fun v hv => (Finset.mem_filter.mp hv).2))
  obtain ⟨Y,hInt,hY,hMass⟩ := private_round_after_clip_positive_groups R hR0 hRC hRM hRS
    rc color hc0 (fun _ => rfl) A ed x gvars owner hOwn hGroup hw hColor hLoad hSQ
    p q hq0 hp1 hClip hQ d hd η W Λ hW hη hΛ0 hΛ hF hPen hD
  have hy (c : C) (S : Finset V) (hS : ∀ v∈S,color v=c) :
      rankLoad Y S ≤ finiteContractRank (r c) J (S.image (rep c)) := by
    have hy0 := hY S
    have hEq : R S=rc c S := by
      unfold R
      rw [Finset.sum_eq_single c]
      · rw [Finset.filter_eq_self.mpr hS]
      · intro b _ hne
        rw [show S.filter (fun v => color v=b)=∅ by
          ext v; simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
          exact fun hv => hne (hv.2.symm.trans (hS v hv.1)),hc0]
      · simp
    change rankLoad Y S≤rc c S
    rw [← hEq]
    exact hy0
  exact private_original_rainbow_insertion_certificate r hr slot rep color hSlotColor hPar J hJ Y
    (fun v => by rcases hInt v with h|h <;> simp [h]) hy A ed hSlot owner
    (fun g e he v hv => (hOwn g v).mp (hGroup g e he hv)) x hMass

#print axioms private_round_join_prescribed_when_caps
end
end MatroidBounds
