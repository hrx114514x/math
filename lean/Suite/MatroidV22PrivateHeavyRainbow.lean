import Suite.MatroidV22PrivateHeavyCoverage
import Suite.MatroidV22PrivateHeavyProduct
import Suite.MatroidV22PrivateNearRainbow

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E G C : Type} [Fintype V] [Fintype C] [Fintype G] [DecidableEq V] [DecidableEq E]
  [DecidableEq G] [DecidableEq C] [Nonempty G]

/-- Actual §2 heavy-family theorem, without assuming that the full
groups are cliques. The sufficient threshold is written exactly. -/
theorem private_heavy_families_rainbow
    (A : G → Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ a,0≤x a)
    (color : V → C)
    (hColor : ∀ g a,a∈A g → Set.InjOn color (↑(ed a) : Set V))
    (k C₀ : ℝ) (hk : 0≤k) (hC : 0≤C₀)
    (hK : ∀ g a,a∈A g → ((ed a).card:ℝ)=k)
    (hMass : ∀ g,rankLoad x (A g)≤k)
    (hCov : ∀ g a,a∈A g → k-C₀≤rankLoad x ((A g).filter (fun b => (ed a∩ed b).Nonempty)))
    (p : G → V → ℝ) (hP : ∀ g v,p g v=rankLoad x ((A g).filter (fun a => v∈ed a)))
    (hp : ∀ g v,p g v≤1)
    (hHeavy : ∀ g,k/2≤rankLoad x ((A g).filter (fun a => ∀ v∈ed a,1/2<p g v)))
    (owner : V → Option G) (hOwn : ∀ g v,owner v=some g ↔ 1/2<p g v)
    (y : V → ℝ) (hy0 : ∀ v,0≤y v) (hyOwn : ∀ g v,owner v=some g → y v=p g v)
    (slot : C → E → V) (hSlot : ∀ c a,slot c a∈ed a) (hSlotColor : ∀ c a,color (slot c a)=c)
    (rOrig : C → Finset E → ℕ) (rc : C → Finset V → ℕ) (r : Finset V → ℕ)
    (hPull : ∀ c S,rOrig c S=rc c (S.image (slot c))) (hr : FiniteRankAxioms rc)
    (h0 : r ∅=0) (hc : ∀ S,r S≤S.card) (hm : ∀ ⦃S T⦄,S⊆T → r S≤r T)
    (hs : ∀ S T,r (S∪T)+r (S∩T)≤r S+r T)
    (hSplit : ∀ T,r T=∑ c,rc c (T.filter (fun e => color e=c)))
    (hy : ∀ T,rankLoad y T≤r T) :
    let ε := Real.exp (-2*C₀)/(64*(C₀+1))
    let R := ⌈12*(1+2*C₀/ε^2)⌉₊
    (R:ℝ)≤Real.exp (-2*C₀)*k/8 →
    ∃ L : G → Finset E,
      (∀ g,L g⊆(A g).filter (fun a => ∀ v∈ed a,1/2<p g v) ∧ Real.exp (-2*C₀)*k/4≤rankLoad x (L g)) ∧
      ∀ choice : Finset E, (∀ e∈choice,∃ g,e∈L g) →
        (∀ g,(choice∩L g).card≤1) → ∀ c,rOrig c choice=choice.card := by
  classical
  dsimp only
  intro hR
  let ε := Real.exp (-2*C₀)/(64*(C₀+1))
  have hε : 0<ε := by unfold ε; positivity
  let H (g : G) := (A g).filter (fun a => ∀ v∈ed a,1/2<p g v)
  let gvars (g : G) := (Finset.univ : Finset V).filter (fun v => 1/2<p g v)
  let Λ (g : G) := ∑ a∈A g,x a*(∑ v∈ed a,(1-p g v))
  have hOwn' (g : G) (v : V) : v∈gvars g ↔ owner v=some g := by simp [gvars,hOwn]
  have hGroup (g : G) (a : E) (ha : a∈H g) : ed a⊆gvars g := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,(Finset.mem_filter.mp ha).2 v hv⟩
  have hyG (g : G) (v : V) (hv : v∈gvars g) : y v=p g v := hyOwn g v ((hOwn' g v).mp hv)
  have hp0 (g : G) (v : V) : 0≤p g v := by rw [hP]; exact Finset.sum_nonneg (fun a _ => hx a)
  have hLoad (g : G) (v : V) : rankLoad x ((H g).filter (fun a => v∈ed a))≤1 := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (fun a _ _ => hx a))
    change rankLoad x ((A g).filter (fun a => v∈ed a))≤1
    rw [← hP]
    exact hp g v
  have hBoth (g : G) (a : E) (ha : a∈A g) :=
    private_heavy_cover_and_pair_budget (A g) ed x (fun a _ => hx a) a k C₀ (hK g a ha)
      (p g) (hP g) (hp g) (hCov g a ha)
  have hBudget (g : G) (a : E) (ha : a∈A g) :=
    (hBoth g a ha).2
  have hSQ (v : V) : (∑ u : V,(privateActualPairMass H ed x owner v u)^2)≤C₀ := by
    cases hv : owner v with
    | none =>
      have he (u : V) : privateActualPairMass H ed x owner v u=0 := by
        by_cases h : v=u <;> simp [privateActualPairMass,h,hv]
      simp [he,hC]
    | some g =>
      have hEq (u : V) : privateActualPairMass H ed x owner v u =
          if u=v then 0 else rankLoad x (((H g).filter (fun a => v∈ed a)).filter (fun a => u∈ed a)) := by
        by_cases h : u=v
        · simp [privateActualPairMass,h]
        · have hN : v≠u := Ne.symm h
          by_cases ho : owner u=some g
          · rw [if_neg h]
            change (if v=u then 0 else _) = _
            simp only [if_neg hN,hv,if_pos ho]
            congr 1
            ext a; simp only [Finset.mem_filter]; tauto
          · have hEmp : ((H g).filter (fun a => v∈ed a)).filter (fun a => u∈ed a)=∅ := by
              apply Finset.not_nonempty_iff_eq_empty.mp
              rintro ⟨a,ha⟩
              exact ho ((hOwn' g u).mp (hGroup g a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
                (Finset.mem_filter.mp ha).2))
            simp [privateActualPairMass,hN,h,hv,ho,hEmp,rankLoad]
      simp_rw [hEq]
      exact private_overlap_square_from_label_budget (A g) (H g) (Finset.filter_subset _ _) ed x v
        (fun a _ => hx a) C₀ hC ((hP g v).symm ▸ hp g v) (hBudget g)
  obtain ⟨Y,hInt,hY,hRound⟩ := private_simultaneous_rounding_exact r h0 hc hm hs rc color hr.zero hSplit
    H ed x gvars owner hOwn' hGroup (fun _ a _ => hx a)
    (fun g a ha => hColor g a (Finset.mem_filter.mp ha).1) hLoad
    ε C₀ hε hC hSQ y hy0 hy
  let L (g : G) := (H g).filter (fun a => ∀ v∈ed a,Y v=1)
  refine ⟨L,?_,?_⟩
  · intro g
    refine ⟨Finset.filter_subset _ _,?_⟩
    have hF : Real.exp (-2*C₀)*k/2≤∑ a∈H g,x a*(∏ v∈ed a,y v) := by
      have hn : Real.exp (-2*C₀)*(k/2)≤Real.exp (-2*C₀)*rankLoad x (H g) :=
        mul_le_mul_of_nonneg_left (hHeavy g) (Real.exp_pos _).le
      have hh : Real.exp (-2*C₀)*rankLoad x (H g)≤∑ a∈H g,x a*(∏ v∈ed a,y v) := by
        unfold rankLoad
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro a ha
        rw [mul_comm (Real.exp _)]
        apply mul_le_mul_of_nonneg_left _ (hx a)
        have h := private_heavy_slot_product_lower (ed a) (p g) C₀
          (fun v hv => ⟨((Finset.mem_filter.mp ha).2 v hv).le,hp g v⟩) (hBoth g a (Finset.mem_filter.mp ha).1).1
        have hEq : (∏ v∈ed a,p g v)=∏ v∈ed a,y v :=
          Finset.prod_congr rfl (fun v hv => (hyG g v (hGroup g a ha hv)).symm)
        exact h.trans_eq hEq
      rw [← mul_div_assoc] at hn
      exact hn.trans hh
    have hSlackBound : Λ g≤C₀*k := by
      unfold Λ
      apply le_trans _ (mul_le_mul_of_nonneg_left (hMass g) hC)
      rw [rankLoad,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      rw [mul_comm C₀]
      exact
        mul_le_mul_of_nonneg_left (hBoth g a ha).1 (hx a)
    have hPenalty : (∑ v∈gvars g,(1-(y v)^2))≤4*C₀*k := by
      have hEq : (∑ v∈gvars g,(1-(y v)^2))=(∑ v∈gvars g,(1-(p g v)^2)) :=
        Finset.sum_congr rfl (fun v hv => by rw [hyG g v hv])
      rw [hEq]
      have h := private_heavy_penalty_bound (p g) (fun v => ⟨hp0 g v,hp g v⟩)
      rw [← private_heavy_slack_double_count (A g) ed x (p g) (hP g)] at h
      change _≤4*Λ g at h
      linarith only [h,hSlackBound]
    have hOut : (∑ a∈H g,x a*(∏ v∈ed a,Y v))=rankLoad x (L g) := by
      convert private_integral_monomial_mass_as_survival (H g) ed x Y hInt using 2
      ext a
      simp [L]
    exact private_heavy_rounding_constant C₀ k ((⌈12*(1+2*C₀/ε^2)⌉₊:ℕ):ℝ)
      _ _ _ hC hk hF hPenalty hR ((hRound g).trans_eq hOut)
  · intro choice hCh hRain c
    let own (v : V) := (owner v).getD (Classical.choice inferInstance)
    have hOwnL (g : G) (a : E) (ha : a∈L g) (v : V) (hv : v∈ed a) : own v=g := by
      simp [own,(hOwn' g v).mp (hGroup g a (Finset.mem_filter.mp ha).1 hv)]
    have hSelected (cs : C) (S : Finset V) (hCS : ∀ v∈S,color v=cs)
        (hY1 : ∀ v∈S,Y v=1) : rc cs S=S.card := by
      have hR : r S=rc cs S := by
        rw [hSplit,Finset.sum_eq_single cs]
        · rw [Finset.filter_eq_self.mpr hCS]
        · intro j _ hne
          rw [show S.filter (fun v => color v=j)=∅ by
            ext v; simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
            exact fun hv => hne (hv.2.symm.trans (hCS v hv.1)),hr.zero]
        · simp
      have hMass : rankLoad Y S=S.card := by
        unfold rankLoad
        rw [Finset.sum_congr rfl (fun v hv => hY1 v hv)]
        simp
      apply le_antisymm (hr.cardLe cs S)
      have h := hY S
      rw [hMass,hR] at h
      exact_mod_cast h
    have hCS (e : E) (he : e∈choice) : Y (slot c e)=1 := by
      obtain ⟨g,hg⟩ := hCh e he
      exact (Finset.mem_filter.mp hg).2 _ (hSlot c e)
    have hInj : Set.InjOn (slot c) (↑choice : Set E) := by
      intro e he a ha eq
      have he' : e∈choice := he
      have ha' : a∈choice := ha
      obtain ⟨g,hg⟩ := hCh e he'
      obtain ⟨j,hj⟩ := hCh a ha'
      have hEq : j=g := (hOwnL j a hj _ (hSlot c a)).symm.trans
        (eq ▸ hOwnL g e hg _ (hSlot c e))
      rw [hEq] at hj
      exact Finset.card_le_one.mp (hRain g) _ (Finset.mem_inter.mpr ⟨he',hg⟩)
        _ (Finset.mem_inter.mpr ⟨ha',hj⟩)
    rw [hPull,hSelected c _ (fun v hv => by obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hv; exact hSlotColor c e)
      (fun v hv => by obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv; exact hCS e he),
      Finset.card_image_of_injOn hInj]

#print axioms private_heavy_families_rainbow
end
end MatroidBounds
