import Suite.FKSGroupGainCleanDispatch
import Suite.FKSGroupGainTestedCleanRow
import Suite.FKSGroupGainDirtyMean
import Suite.FKSSamplingCleanSingleLedger

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3800000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_clean_component_usable_sides (ed : E→Finset V) (h : E→ℝ) (τ σ ℓ : ℝ)
    (s t a b : Finset E) (D : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (hA : A.active=priceHigh h τ Finset.univ) (hT : T.active=priceHigh h τ Finset.univ) :
    (∀ e∈a,T.usable e) ∧ (∀ e∈b,A.usable e) := by
  have n (u : Finset E) (e : E) : 0≤lowInterference ed h τ u e :=
    Finset.sum_nonneg fun j _=>A.price_nonneg j
  have l₀ : 0≤∑ e∈a,lowInterference ed h τ t e := Finset.sum_nonneg fun e _=>n t e
  have r₀ : 0≤∑ e∈b,lowInterference ed h τ s e := Finset.sum_nonneg fun e _=>n s e
  constructor
  · intro e he
    have H := Finset.single_le_sum (f:=lowInterference ed h τ t) (fun e _=>n t e) he
    refine ⟨?_,by linarith only [H,D.clean,r₀]⟩
    rw [hT]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (D.left he)).2⟩
  · intro e he
    have H := Finset.single_le_sum (f:=lowInterference ed h τ s) (fun e _=>n s e) he
    refine ⟨?_,by linarith only [H,D.clean,l₀]⟩
    rw [hA]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (D.right he)).2⟩

theorem gain_dirty_mean_cost_le_one {ed : E→Finset V} {h : E→ℝ} {τ σ ℓ : ℝ}
    {s t : Finset E}
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E→Option V) (K : GainDirtyCostRow A c) (Q : GainDirtyCostRow T d)
    (hmin : ∀ e,2≤(ed e).card) (z : highComponentVertex h τ s t) :
    gainDirtyMeanCost A T c d K Q z≤1 := by
  have aux {u v : Finset E} (D : TolerantSamplingDraw ed h u τ σ ℓ)
      (B : TolerantSamplingDraw ed h v τ σ ℓ) (c : E→Option V) (K : GainDirtyCostRow D c)
      (e : GainHighLabelType h τ) : B.gainMeanOrdinary e.1 + K.pivotFee D c v e≤1 := by
    have H := B.gain_mean_ordinary_bound e.1 (hmin e.1)
    have J : K.pivotFee D c v e≤1/3 := by
      unfold GainDirtyCostRow.pivotFee RetainedStarCatalogue.gainPivotResidual
      split
      · exact K.cat.gainLiveResidual_unit_third _ _ _ _
      · norm_num
    linarith only [H,J]
  rcases z with e|e
  · exact aux A T c K (gainHighLabelOfCut h τ s e)
  · exact aux T A d Q (gainHighLabelOfCut h τ t e)

theorem gain_tested_component_upper
    (ed : E→Finset V) (h : E→ℝ) (τ σ ℓ : ℝ) (p : Finset E→ℝ) (Bad : Finset E→Prop)
    (s t : Finset E) (C : highComponentType ed h τ s t)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (hA : A.active=priceHigh h τ Finset.univ) (hT : T.active=priceHigh h τ Finset.univ)
    (c d : E→Option V) (K : GainDirtyCostRow A c) (Q : GainDirtyCostRow T d)
    (hTest : SamplingTests ed h p Bad τ (σ*τ))
    (hs : 0<p s) (ht : 0<p t) (hS : Matching ed s) (hM : Matching ed t)
    (hi : Function.Injective ed)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2≤(ed e).card)
    (hKeepK : ∀ e,K.keep e → lowInterference ed h τ t e.1≤σ*τ)
    (hKeepQ : ∀ e,Q.keep e → lowInterference ed h τ s e.1≤σ*τ)
    (hCovK : ∀ e,K.cat.isLeaf e → K.keep e → K.cat.creditData.active
      (gainHighProject (priceHigh h τ Finset.univ) t) (A.gainHighLabel c e) →
      K.cover e∈gainHighProject (priceHigh h τ Finset.univ) t ∧ K.cat.leaf e∈ed (K.cover e).1)
    (hCovQ : ∀ e,Q.cat.isLeaf e → Q.keep e → Q.cat.creditData.active
      (gainHighProject (priceHigh h τ Finset.univ) s) (T.gainHighLabel d e) →
      Q.cover e∈gainHighProject (priceHigh h τ Finset.univ) s ∧ Q.cat.leaf e∈ed (Q.cover e).1)
    (hℓ : ℓ∈samplingToleranceInterval)
    (off : highComponentVertex h τ s t → ℝ)
    (hOff : off = fun e=>e.elim (fun f=>T.offset f.1) (fun f=>A.offset f.1)) :
    let a := priceHigh h τ s
    let b := priceHigh h τ t
    let U := actualComponentVertices ed a b C
    let v : ℝ := U.card
    let ν := twowayHighNu ed h τ s t C
    let dty := C∈actualDirtyComponents ed h τ σ Bad s t
    let bd := samplingSmallBoundary ed h τ σ ℓ s t off C
    let b₄ := SamplingB4StructuralShape ed a b C
    let b₆ := SamplingB6PossibleZeroShape ed h a b C
    let J := SamplingJSingle ed a b C
    let net := ν-((∑ e∈U,gainDirtyMeanCost A T c d K Q e)-gainActualComponentReserve ed a b C)
    (samplingLedgerP v ν dty bd b₄ b₆+samplingLedgerP₀ v ν dty)/20000+
      samplingLedgerJ dty J/16-2*samplingLedgerD₀ dty-2*samplingLedgerD₁ dty bd ≤ net := by
  classical
  intro a b U v ν dty bd b₄ b₆ J net
  have hCard := actual_component_graph_card_cases ed a b C
  dsimp only at hCard
  have hV : (U.card:ℝ)-2≤ν := by
    change (U.card:ℝ)-2≤2*((actualComponentLinks ed a b C).card:ℝ)-(U.card:ℝ)
    have H : U.card≤(actualComponentLinks ed a b C).card+1 := by
      rcases hCard with ⟨_,H⟩|⟨_,H⟩
      · exact H.le
      · exact H.trans (Nat.le_succ _)
    have HR : (U.card:ℝ)≤((actualComponentLinks ed a b C).card:ℝ)+1 := by exact_mod_cast H
    linarith only [HR]
  have hLoose : -2≤net := by
    have HE := gain_actual_component_reserve_image ed a b C
    have HR := gain_component_reserve_nonnegative ed (leftMatchingComponent ed a b C) (rightMatchingComponent ed a b C) hmin
    rw [← HE] at HR
    have H : (∑ e∈U,gainDirtyMeanCost A T c d K Q e)≤v := by
      simpa [v] using (Finset.sum_le_sum (s:=U) (g:=fun _=>(1:ℝ))
        (fun e _=>gain_dirty_mean_cost_le_one A T c d K Q hmin e))
    change v-2≤ν at hV
    unfold net
    linarith only [H,HR,hV]
  have hCast : (3:ℝ)≤v ↔ 3≤U.card := by unfold v; exact_mod_cast Iff.rfl
  by_cases HD : dty
  · by_cases H3 : 3≤U.card
    · have H3' := hCast.mpr H3
      have HH := gain_actual_dirty_mean_closed A T c d K Q C hS hM hi hmin H3
      change ν/20000-2≤net at HH
      simpa [samplingLedgerP,samplingLedgerP₀,samplingLedgerJ,samplingLedgerD₀,samplingLedgerD₁,HD,H3'] using HH
    · have H3' : ¬(3:ℝ)≤v := fun H=>H3 (hCast.mp H)
      simpa [samplingLedgerP,samplingLedgerP₀,samplingLedgerJ,samplingLedgerD₀,samplingLedgerD₁,HD,H3'] using hLoose
  ·
    obtain ⟨D,hPost,hPost'⟩ := gain_tested_clean_component ed h τ σ p Bad s t C hs ht HD hTest
    let l := leftMatchingComponent ed a b C
    let r := rightMatchingComponent ed a b C
    let Q₁ := gain_tested_clean_cost_row D A T c K.cat K.keep K.cover
      (fun e he=>⟨hT.symm ▸ e.2,hKeepK e he⟩) hPost hCovK
    let Q₂ := gain_tested_clean_cost_row D.symm T A d Q.cat Q.keep Q.cover
      (fun e he=>⟨hA.symm ▸ e.2,hKeepQ e he⟩) hPost' hCovQ
    obtain ⟨hAU,hBU⟩ := gain_clean_component_usable_sides ed h τ σ ℓ s t l r D A T hA hT
    have HC : (∑ e∈U,gainDirtyMeanCost A T c d K Q e)=
        (∑ e∈l,T.gainMeanOrdinary e)+(∑ e∈r,A.gainMeanOrdinary e)+Q₁.residual D A T c+Q₂.residual D.symm T A d := by
      classical
      -- Restrict the raw tagged vertex function to the two original sides.
      let f (e : E) := if he : e∈priceHigh h τ Finset.univ then K.pivotFee A c t ⟨e,he⟩ else 0
      let g (e : E) := if he : e∈priceHigh h τ Finset.univ then Q.pivotFee T d s ⟨e,he⟩ else 0
      have HF : (∑ e∈U,gainDirtyMeanCost A T c d K Q e)=
          (∑ e∈l,(T.gainMeanOrdinary e+f e))+(∑ e∈r,(A.gainMeanOrdinary e+g e)) := by
        rw [← gain_actual_component_tagged_sum ed a b C (fun e=>T.gainMeanOrdinary e+f e)
          (fun e=>A.gainMeanOrdinary e+g e)]
        apply Finset.sum_congr rfl
        intro e _
        cases e with
        | inl e =>
          have Hh : e.1∈priceHigh h τ Finset.univ := (gainHighLabelOfCut h τ s e).2
          simp only [gainDirtyMeanCost,Sum.elim_inl,f,dif_pos Hh] <;> rfl
        | inr e =>
          have Hh : e.1∈priceHigh h τ Finset.univ := (gainHighLabelOfCut h τ t e).2
          simp only [gainDirtyMeanCost,Sum.elim_inr,g,dif_pos Hh] <;> rfl
      have H₁ : Q₁.residual D A T c=∑ e∈l,f e := by
        unfold Q₁
        rw [gain_tested_clean_cost_row_residual]
        have hMem : ∀ e∈l, e∈priceHigh h τ Finset.univ :=
          fun e he=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (D.left he)).2⟩
        have hSum : (∑ z∈gainHighProject (priceHigh h τ Finset.univ) l,f z.1)=∑ z∈l,f z :=
          Finset.sum_subtype_of_mem (p:=fun e : E=>e∈priceHigh h τ Finset.univ) f hMem
        rw [← hSum]
        apply Finset.sum_congr rfl
        intro z _
        simp [f,z.2,GainDirtyCostRow.pivotFee]
      have H₂ : Q₂.residual D.symm T A d=∑ e∈r,g e := by
        unfold Q₂
        rw [gain_tested_clean_cost_row_residual]
        have hMem : ∀ e∈r, e∈priceHigh h τ Finset.univ :=
          fun e he=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (D.right he)).2⟩
        have hSum : (∑ z∈gainHighProject (priceHigh h τ Finset.univ) r,g z.1)=∑ z∈r,g z :=
          Finset.sum_subtype_of_mem (p:=fun e : E=>e∈priceHigh h τ Finset.univ) g hMem
        rw [← hSum]
        apply Finset.sum_congr rfl
        intro z _
        simp [g,z.2,GainDirtyCostRow.pivotFee]
      rw [HF,H₁,H₂,Finset.sum_add_distrib,Finset.sum_add_distrib]
      ring
    by_cases H3 : 3≤U.card
    · have H3' := hCast.mpr H3
      have HJ : ¬J := by
        intro H
        have HJ := sampling_J_single_actual_size ed a b C H
        change U.card=2 at HJ
        omega
      by_cases HB : bd
      · simpa [samplingLedgerP,samplingLedgerP₀,samplingLedgerJ,samplingLedgerD₀,samplingLedgerD₁,HD,HB,HJ] using hLoose
      · have HE := gain_actual_clean_nontrivial_dispatch ed h τ σ ℓ s t C A T c d hS hM hli hmin H3 off hOff hℓ HB
          D Q₁ Q₂ hAU hBU
        have HM : ν/20000≤net ∨ ((b₄∨b₆) ∧ 0≤net) := by
          unfold net
          rwa [HC]
        have Hν : 0≤ν := by
          change (3:ℝ)≤v at H3'
          linarith only [hV,H3']
        rcases HM with H|⟨Hmark,H⟩
        · have H0 : 0≤net := (div_nonneg Hν (by norm_num : (0:ℝ)≤20000)).trans H
          by_cases hB4 : b₄
          · simpa [samplingLedgerP,samplingLedgerP₀,samplingLedgerJ,samplingLedgerD₀,samplingLedgerD₁,HD,HB,HJ,H3',hB4] using H0
          · by_cases hB6 : b₆
            · simpa [samplingLedgerP,samplingLedgerP₀,samplingLedgerJ,samplingLedgerD₀,samplingLedgerD₁,HD,HB,HJ,H3',hB4,hB6] using H0
            · simpa [samplingLedgerP,samplingLedgerP₀,samplingLedgerJ,samplingLedgerD₀,samplingLedgerD₁,HD,HB,HJ,H3',hB4,hB6] using H
        · rcases Hmark with HH|HH
          · simpa [samplingLedgerP,samplingLedgerP₀,samplingLedgerJ,samplingLedgerD₀,samplingLedgerD₁,HD,HB,HJ,HH] using H
          · simpa [samplingLedgerP,samplingLedgerP₀,samplingLedgerJ,samplingLedgerD₀,samplingLedgerD₁,HD,HB,HJ,HH] using H
    · have H3' : ¬(3:ℝ)≤v := fun H=>H3 (hCast.mp H)
      have HB : ¬bd := fun H=>H3 H.1
      have HV := gain_actual_component_size ed a b C
      change U.card=l.card+r.card at HV
      obtain ⟨hR,hF⟩ := gain_actual_component_no_isolates_of_usable ed a b C
        (fun e he=>let H:=T.pivot_exists e (hAU e he); ⟨H.choose,H.choose_spec.1⟩)
        (fun e he=>let H:=A.pivot_exists e (hBU e he); ⟨H.choose,H.choose_spec.1⟩)
      change l.biUnion (blockers ed b)=r at hR
      change r.biUnion (blockers ed a)=l at hF
      have hUL : U.Nonempty := by
        rcases Quot.exists_rep C with ⟨e,rfl⟩
        exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
      have hUP := Finset.card_pos.mpr hUL
      have hLpos : 0<l.card := by
        by_cases H : l=∅
        · have H' : r=∅ := by simpa [H] using hR.symm
          have E0 : U.card=0 := by simpa [H,H'] using HV
          exact (Nat.ne_of_gt hUP E0).elim
        · exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr H)
      have hRpos : 0<r.card := by
        by_cases H : r=∅
        · have H' : l=∅ := by simpa [H] using hF.symm
          have E0 : U.card=0 := by simpa [H,H'] using HV
          exact (Nat.ne_of_gt hUP E0).elim
        · exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr H)
      obtain ⟨f,hf⟩ := Finset.card_eq_one.mp (show l.card=1 by omega)
      obtain ⟨g,hg⟩ := Finset.card_eq_one.mp (show r.card=1 by omega)
      have hMeet : (ed f∩ed g).Nonempty := by
        rw [hf,Finset.singleton_biUnion,hg] at hR
        have H : g∈blockers ed b f := hR.symm ▸ Finset.mem_singleton_self g
        exact Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp H).2
      have Hlinks : componentLinks ed l r={(f,g)} := by
        simp only [componentLinks,hf,hg,Finset.singleton_product,Finset.image_singleton]
        exact Finset.filter_eq_self.mpr (fun p hp=>by rw [Finset.mem_singleton.mp hp]; exact hMeet)
      have Hν : ν=0 := by
        change 2*((actualComponentLinks ed a b C).card:ℝ)-(U.card:ℝ)=0
        rw [actualComponentLinks_card]
        change 2*((componentLinks ed l r).card:ℝ)-(U.card:ℝ)=0
        have HU : U.card=2 := by omega
        rw [Hlinks,HU]
        norm_num
      have HR := gain_actual_component_reserve_image ed a b C
      change _=gainComponentStaticReserve ed l r at HR
      have HJiff : J ↔ 3≤(ed f).card∧3≤(ed g).card∧(ed f).card≠(ed g).card∧
          ((ed f).card≤4∨(ed g).card≤4) := by
        change (∃ u v,l={u} ∧ r={v} ∧ _) ↔ _
        simp only [hf,hg,Finset.singleton_inj]
        constructor
        · rintro ⟨u,v,rfl,rfl,H⟩
          exact ⟨H.1.1,H.1.2,H.2⟩
        · intro H
          exact ⟨f,g,rfl,rfl,⟨H.1,H.2.1⟩,H.2.2⟩
      have HM := gain_clean_single_exact_live_margin D A T c d Q₁ Q₂ hA hT f g hf hg hMeet hmin
      have HM' : (if J then (1/16:ℝ) else 0)≤net := by
        unfold net
        rw [HC,HR,Hν,zero_sub]
        by_cases HH : J
        · simpa [HH,HJiff.mp HH] using HM
        · have HH' := mt HJiff.mpr HH
          simpa [HH,HH'] using HM
      by_cases HJ : J <;>
        simpa [samplingLedgerP,samplingLedgerP₀,samplingLedgerJ,samplingLedgerD₀,samplingLedgerD₁,HD,HB,HJ,H3'] using HM'

#print axioms gain_clean_component_usable_sides
#print axioms gain_tested_component_upper
end
end FKS
