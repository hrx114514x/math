import Suite.MatroidV22PrivateCliqueBudget
import Suite.MatroidV22PrivateHeavyStart
import Suite.MatroidV22PrivateRainbowSurvival

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E G C : Type} [Fintype V] [Fintype C] [Fintype G] [DecidableEq V] [DecidableEq E]
  [DecidableEq G] [DecidableEq C] [Nonempty G]

/-- Actual Section 3 rounding and retained family construction on the
canonical parallel slots. Feasibility of the own-group weights in the
given simplified ranks is stated explicitly alongside the slot model. -/
theorem private_near_cliques_retain_all_rainbows
    (A : G → Finset E) (ed : E → Finset V) (x : E → ℝ) (hx : ∀ a,0≤x a)
    (f : G → E) (hf : ∀ g,f g∈A g) (color : V → C)
    (hColor : ∀ g a,a∈A g → Set.InjOn color (↑(ed a) : Set V))
    (hFull : ∀ g v,∃ o∈ed (f g),color o=color v)
    (hMeet : ∀ g a,a∈A g → ∀ b,b∈A g → (ed a∩ed b).Nonempty)
    (d : ℝ) (hd : 0<d) (η : G → ℝ) (hη : ∀ g,0≤η g ∧ η g≤1/100)
    (hK : ∀ g a,a∈A g → ((ed a).card:ℝ)=d+1)
    (hW : ∀ g,rankLoad x (A g)=d-η g)
    (p : G → V → ℝ) (hP : ∀ g v,p g v=rankLoad x ((A g).filter (fun a => v∈ed a)))
    (hp : ∀ g v,p g v≤1)
    (owner : V → Option G) (hOwn : ∀ g v,owner v=some g ↔ 1/2<p g v)
    (y : V → ℝ) (hy0 : ∀ v,0≤y v) (hyOwn : ∀ g v,owner v=some g → y v=p g v)
    (slot : C → E → V) (hSlot : ∀ c a,slot c a∈ed a) (hSlotColor : ∀ c a,color (slot c a)=c)
    (rOrig : C → Finset E → ℕ) (rc : C → Finset V → ℕ) (r : Finset V → ℕ)
    (hPull : ∀ c S,rOrig c S=rc c (S.image (slot c))) (hr : FiniteRankAxioms rc)
    (h0 : r ∅=0) (hc : ∀ S,r S≤S.card) (hm : ∀ ⦃S T⦄,S⊆T → r S≤r T)
    (hs : ∀ S T,r (S∪T)+r (S∩T)≤r S+r T)
    (hSplit : ∀ T,r T=∑ c,rc c (T.filter (fun e => color e=c)))
    (hy : ∀ T,rankLoad y T≤r T) :
    ∃ L : G → Finset E,
      (∀ g,L g⊆A g ∧
        rankLoad x (A g)-4*((d+1)/d)*(rankLoad x (A g)*η g+1)-12300≤rankLoad x (L g)) ∧
      ∀ choice : Finset E, (∀ e∈choice,∃ g,e∈L g) →
        (∀ g,(choice∩L g).card≤1) → ∀ c,rOrig c choice=choice.card := by
  classical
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
  have hBudget (g : G) (a : E) (ha : a∈A g) :
      (∑ b∈A g,x b*max (0:ℝ) (((ed a∩ed b).card:ℝ)-1))≤2 := by
    have h := private_clique_per_label_overlap_budget (A g) ed x a (d+1) (hK g a ha)
      (hMeet g a ha) (fun v => (hP g v).symm ▸ hp g v)
    linarith only [h,hW g,(hη g).2]
  have hSQ (v : V) : (∑ u : V,(privateActualPairMass H ed x owner v u)^2)≤2 := by
    cases hv : owner v with
    | none =>
      have he (u : V) : privateActualPairMass H ed x owner v u=0 := by
        by_cases h : v=u <;> simp [privateActualPairMass,h,hv]
      simp [he]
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
        (fun a _ => hx a) 2 (by norm_num) ((hP g v).symm ▸ hp g v) (hBudget g)
  obtain ⟨Y,hInt,hY,hRound⟩ := private_simultaneous_rounding_exact r h0 hc hm hs rc color hr.zero hSplit
    H ed x gvars owner hOwn' hGroup (fun _ a _ => hx a)
    (fun g a ha => hColor g a (Finset.mem_filter.mp ha).1) hLoad
    (1/16) 2 (by norm_num) (by norm_num) hSQ y hy0 hy
  let L (g : G) := (H g).filter (fun a => ∀ v∈ed a,Y v=1)
  refine ⟨L,?_,?_⟩
  · intro g
    refine ⟨(Finset.filter_subset _ _).trans (Finset.filter_subset _ _),?_⟩
    have hStart := private_near_heavy_monomial_start (A g) ed x (p g) (fun a _ => hx a)
      (fun v => ⟨hp0 g v,hp g v⟩)
    have hStart' : rankLoad x (A g)-3*Λ g ≤ ∑ a∈H g,x a*(∏ v∈ed a,y v) := by
      convert hStart using 1
      apply Finset.sum_congr rfl
      intro a ha
      congr 1
      exact Finset.prod_congr rfl (fun v hv => hyG g v (hGroup g a ha hv))
    have hPen := private_heavy_penalty_bound (p g) (fun v => ⟨hp0 g v,hp g v⟩)
    have hPen' : (∑ v∈gvars g,(1-(y v)^2))≤4*Λ g := by
      have hEq : (∑ v∈gvars g,(1-(y v)^2))=(∑ v∈gvars g,(1-(p g v)^2)) :=
        Finset.sum_congr rfl (fun v hv => by rw [hyG g v hv])
      rw [hEq]
      unfold Λ
      rw [private_heavy_slack_double_count (A g) ed x (p g) (hP g)]
      exact hPen
    have hΛ : 0≤Λ g := Finset.sum_nonneg (fun a _ =>
      mul_nonneg (hx a) (Finset.sum_nonneg (fun v _ => sub_nonneg.mpr (hp g v))))
    have hΛUpper : Λ g≤((d+1)/d)*(rankLoad x (A g)*η g+1) := by
      have h := private_actual_clique_slack_bound (A g) ed x (fun a _ => hx a) color (hColor g)
        (f g) (hf g) (hFull g) (hMeet g) d (η g) hd (hK g) (hW g)
        (fun v => (hP g v).symm ▸ hp g v)
      convert h using 1
      exact Finset.sum_congr rfl (fun a _ => by simp only [hP])
    have hFinal := hRound g
    have hOut : (∑ a∈H g,x a*(∏ v∈ed a,Y v))=rankLoad x (L g) := by
      convert private_integral_monomial_mass_as_survival (H g) ed x Y hInt using 2
      ext a
      simp [L]
    rw [hOut] at hFinal
    have hR : (⌈12*(1+2*(2:ℝ)/(1/16)^2)⌉₊:ℕ)=12300 := by norm_num
    rw [hR] at hFinal
    norm_num at hFinal hPen'
    change rankLoad x (A g)-4*((d+1)/d)*(rankLoad x (A g)*η g+1)-12300 ≤ rankLoad x (L g)
    linarith only [hFinal,hStart',hPen',hΛ,hΛUpper]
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

#print axioms private_near_cliques_retain_all_rainbows
end
end MatroidBounds
