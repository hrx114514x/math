import Suite.MatroidV22PrivateContractedPullback

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C G : Type} [Fintype E] [Fintype V] [Fintype C] [Fintype G]
  [DecidableEq E] [DecidableEq V] [DecidableEq C] [DecidableEq G] [Nonempty C]

/-- Literal simultaneous insertion from the positive survivors of the
residual rounding. Original prescribed labels are handled by their
zero-rank parallel slots, not by ruling them out of the input. -/
theorem private_original_rainbow_insertion_certificate
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (slot : C → E → V) (rep : C → V → E) (color : V → C)
    (hColor : ∀ c e,color (slot c e)=c)
    (hPar : ∀ c e,r c {e,rep c (slot c e)}≤1)
    (J : Finset E) (hJ : ∀ c,r c J=J.card)
    (Y : V → ℝ) (hY0 : ∀ v,0≤Y v)
    (hY : ∀ c S,(∀ v∈S,color v=c) → rankLoad Y S≤finiteContractRank (r c) J (S.image (rep c)))
    (A : G → Finset E) (ed : E → Finset V) (hSlot : ∀ c e,slot c e∈ed e)
    (owner : V → Option G) (hOwn : ∀ g e,e∈A g → ∀ v∈ed e,owner v=some g)
    (x : E → ℝ) (hPos : ∀ g,0<rankLoad x ((A g).filter (fun e => ∀ v∈ed e,Y v=1))) :
    ∃ chooseLabel : G → E, Function.Injective chooseLabel ∧
      (∀ g,chooseLabel g∈A g ∧ chooseLabel g∉J) ∧
      ∀ c,r c ((Finset.univ.image chooseLabel)∪J)=((Finset.univ.image chooseLabel)∪J).card := by
  classical
  have hExists (g : G) : ∃ a∈A g,∀ v∈ed a,Y v=1 := by
    have hN : ((A g).filter (fun e => ∀ v∈ed e,Y v=1)).Nonempty := by
      by_contra h
      have hEmpty := Finset.not_nonempty_iff_eq_empty.mp h
      have hh := hPos g
      rw [hEmpty] at hh
      simpa [rankLoad] using hh
    obtain ⟨a,ha⟩ := hN
    exact ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  choose a hA hYa using hExists
  let S := Finset.univ.image a
  have hOwner (g : G) (c : C) : owner (slot c (a g))=some g :=
    hOwn g (a g) (hA g) _ (hSlot c (a g))
  have hInjA (c : C) : Function.Injective (fun g => slot c (a g)) := by
    intro i j he
    change slot c (a i)=slot c (a j) at he
    exact Option.some.inj ((hOwner i c).symm.trans (by rw [he]; exact hOwner j c))
  let c₀ : C := Classical.choice inferInstance
  have hNot (g : G) : a g∉J := by
    intro he
    have hZero := private_original_parallel_forced_zero r hr rep color J Y hY0 hY (a g) he (slot c₀ (a g))
      (by rw [hColor]; exact hPar c₀ (a g))
    have hOne := hYa g _ (hSlot c₀ (a g))
    linarith
  have hDis : Disjoint S J := by
    rw [Finset.disjoint_left]
    intro e he heJ
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp he
    exact hNot g heJ
  have hInject (c : C) : Set.InjOn (slot c) (↑S : Set E) := by
    intro e he f hf heq
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    exact congrArg a (hInjA c heq)
  have hRank (c : C) :
      finiteContractRank (r c) J ((S.image (slot c)).image (rep c))=(S.image (slot c)).card := by
    let B := S.image (slot c)
    have hRankUpper : finiteContractRank (r c) J (B.image (rep c))≤B.card := by
      have hS := hr.submod c (B.image (rep c)) J
      have hC : r c (B.image (rep c))≤B.card := (hr.cardLe _ _).trans Finset.card_image_le
      unfold finiteContractRank
      omega
    apply le_antisymm hRankUpper
    have hFeas := hY c B (fun v hv => by
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hv
      exact hColor c e)
    have hMass : rankLoad Y B=B.card := by
      unfold rankLoad
      trans ∑ v∈B,(1:ℝ)
      · apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp he
        exact hYa g _ (hSlot c (a g))
      · simp
    rw [hMass] at hFeas
    exact_mod_cast hFeas
  exact ⟨a,fun i j h => hInjA c₀ (congrArg (slot c₀) h),fun g => ⟨hA g,hNot g⟩,
    private_extend_with_original_rank_certificate r hr slot rep hPar J S hDis hJ hInject hRank⟩

#print axioms private_original_rainbow_insertion_certificate
end
end MatroidBounds
