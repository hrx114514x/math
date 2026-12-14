import Suite.FKSGroupGainFiveStarActual
import Suite.FKSGroupGainSixWeakActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

def GainCleanComponent.smallB4
    (_ : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ) : Prop :=
  (∃ f, a={f} ∧ b.card=3 ∧ ((ed f).card=3∨(ed f).card=4) ∧
    ∀ e∈b,(ed e).card=2 ∧ (ℓ+20*σ)*τ<A.offset e) ∨
  (∃ f, b={f} ∧ a.card=3 ∧ ((ed f).card=3∨(ed f).card=4) ∧
    ∀ e∈a,(ed e).card=2 ∧ (ℓ+20*σ)*τ<T.offset e)

def GainCleanComponent.smallB6
    (_ : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ) : Prop :=
  a.card=3 ∧ b.card=3 ∧ rankList222 ed a ∧ rankList222 ed b ∧
    (∀ e∈a,ℓ*τ<T.offset e) ∧ (∀ e∈b,ℓ*τ<A.offset e)

theorem gain_component_static_reserve_symm (ed : E → Finset V) (a b : Finset E) :
    gainComponentStaticReserve ed a b=gainComponentStaticReserve ed b a := by
  classical
  let F (k : E×E) : ℝ := (99/100)*
    gainLinkReserve ed Finset.univ (fun e f=>gainStaticRankReserve (ed e).card (ed f).card) k.1 k.2
  have hF (e f : E) : F (e,f)=F (f,e) := by
    unfold F gainLinkReserve
    simp only [Finset.mem_univ,true_and]
    by_cases H : e=f
    · subst f
      rfl
    · by_cases G : Disjoint (ed e) (ed f)
      · simp [G,G.symm,H,(Ne.symm H)]
      · have J : ¬Disjoint (ed f) (ed e) := fun h=>G h.symm
        simp [G,J,H,(Ne.symm H),gainStaticRankReserve_symm (ed e).card (ed f).card]
  change (∑ e∈componentLinks ed a b,F e)=(∑ e∈componentLinks ed b a,F e)
  have Himg : (componentLinks ed a b).image Prod.swap=componentLinks ed b a := by
    ext e
    rcases e with ⟨f,g⟩
    constructor
    · rintro hp
      obtain ⟨⟨u,v⟩,he,hh⟩ := Finset.mem_image.mp hp
      simp only [Prod.swap_prod_mk,Prod.mk.injEq] at hh
      obtain ⟨rfl,rfl⟩ := hh
      obtain ⟨hP,hD⟩ := Finset.mem_filter.mp he
      have H := Finset.mem_product.mp hP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨H.2,H.1⟩,by rwa [Finset.inter_comm]⟩
    · intro hp
      obtain ⟨hP,hD⟩ := Finset.mem_filter.mp hp
      have H := Finset.mem_product.mp hP
      exact Finset.mem_image.mpr ⟨(g,f),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨H.2,H.1⟩,by rwa [Finset.inter_comm]⟩,rfl⟩
  rw [← Himg,Finset.sum_image (fun _ _ _ _ h=>Prod.swap_injective h)]
  apply Finset.sum_congr rfl
  intro p _
  rcases p with ⟨e,f⟩
  exact hF e f

/-- All examined nonboundary clean trees of size three to six, with
their exact finite ordinary means and restricted live catalogue costs.
The only possible zero-margin exits carry the literal B4 or B6 data. -/
theorem GainCleanComponent.actual_small_nonboundary_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E → Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2 ≤ (ed e).card)
    (ha0 : 0<a.card) (hb0 : 0<b.card) (hsize : 3 ≤ a.card+b.card ∧ a.card+b.card ≤ 6)
    (hTree : a.card+b.card=(componentLinks ed a b).card+1)
    (hF : b.biUnion (blockers ed (priceHigh h τ s))=a)
    (hR : a.biUnion (blockers ed (priceHigh h τ t))=b)
    (hAU : ∀ e∈a,T.usable e) (hBU : ∀ e∈b,A.usable e)
    (hAW : ∀ e∈a,T.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ))
    (hBW : ∀ e∈b,A.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ)) :
    let ν := ((a.card+b.card:ℕ):ℝ)-2
    let margin := ν-((∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+
      K.residual C A T c+Q.residual C.symm T A d-gainComponentStaticReserve ed a b)
    ν/20000 ≤ margin ∨ ((C.smallB4 A T ∨ C.smallB6 A T) ∧ 0 ≤ margin) := by
  classical
  dsimp only
  let oa := ∑ e∈a,T.gainMeanOrdinary e
  let ob := ∑ e∈b,A.gainMeanOrdinary e
  let rk := K.residual C A T c
  let rq := Q.residual C.symm T A d
  let res := gainComponentStaticReserve ed a b
  let ν := ((a.card+b.card:ℕ):ℝ)-2
  have hRes : 0 ≤ res := gain_component_reserve_nonnegative ed a b hmin
  have hResSwap : gainComponentStaticReserve ed b a=res := (gain_component_static_reserve_symm ed a b).symm
  have hL' := componentLinks_card_swap ed a b
  change ν/20000 ≤ ν-(oa+ob+rk+rq-res) ∨ ((C.smallB4 A T ∨ C.smallB6 A T) ∧ 0 ≤ ν-(oa+ob+rk+rq-res))
  have hSmall (an bn : ℕ) (ha : a.card=an) (hb : b.card=bn) :
      ν=(an:ℝ)+(bn:ℝ)-2 := by unfold ν; rw [ha,hb,Nat.cast_add]
  by_cases h6 : a.card+b.card=6
  · have hNU : ν=4 := by unfold ν; rw [h6]; norm_num
    have hWeak (H : (∃ e∈a,T.isStrict e) ∨ (∃ e∈b,A.isStrict e) ∨
        (a.card=2 ∧ ∀ e∈a,T.isTied e) ∨ (b.card=2 ∧ ∀ e∈b,A.isTied e)) :
        ν/20000 ≤ ν-(oa+ob+rk+rq-res) := by
      have HX := C.actual_six_weak_margin A T c d K Q hs ht hli hmin h6 H
      dsimp only at HX
      change (4:ℝ)/20000 ≤ 4-(oa+ob+rk+rq) at HX
      rw [hNU]
      linarith only [HX,hRes]
    have hCases : a.card=1∨a.card=2∨a.card=3∨a.card=4∨a.card=5 := by omega
    rcases hCases with ha|ha|ha|ha|ha
    · have ⟨f,hf⟩ := Finset.card_eq_one.mp ha
      have hf' : f∈a := hf.symm ▸ Finset.mem_singleton_self f
      exact Or.inl (hWeak (Or.inl ⟨f,hf',C.symm.singleton_center_strict T f hf hR (hAU f hf')⟩))
    · by_cases H : ∃ e∈a,T.isStrict e
      · exact Or.inl (hWeak (Or.inl H))
      · exact Or.inl (hWeak (Or.inr (Or.inr (Or.inl ⟨ha,
          C.two_side_both_tied_actual A T ha (by omega) hR hAU hAW (fun e he h=>H ⟨e,he,h⟩)⟩))))
    · have hb : b.card=3 := by omega
      have HX := C.actual_three_three_margin A T c d K Q hs ht hli ha hb (by omega) hmin hAU hBU
      dsimp only at HX
      rw [hNU]
      rcases HX with H|⟨hRA,hRB,hA,hB,H⟩
      · exact Or.inl (by change (4:ℝ)/20000 ≤ 4-(oa+ob+rk+rq) at H; dsimp [oa,ob,rk,rq,res,ν] at *; linarith only [H,hRes])
      · refine Or.inr ⟨Or.inr ⟨ha,hb,hRA,hRB,hA,hB⟩,?_⟩
        change oa+ob+rk+rq ≤ 4 at H
        dsimp [oa,ob,rk,rq,res,ν] at *; linarith only [H,hRes]
    · have hb : b.card=2 := by omega
      by_cases H : ∃ e∈b,A.isStrict e
      · exact Or.inl (hWeak (Or.inr (Or.inl H)))
      · exact Or.inl (hWeak (Or.inr (Or.inr (Or.inr ⟨hb,
          C.symm.two_side_both_tied_actual T A hb (by omega) hF hBU hBW (fun e he h=>H ⟨e,he,h⟩)⟩))))
    · have hb : b.card=1 := by omega
      have ⟨f,hf⟩ := Finset.card_eq_one.mp hb
      have hf' : f∈b := hf.symm ▸ Finset.mem_singleton_self f
      exact Or.inl (hWeak (Or.inr (Or.inl ⟨f,hf',C.singleton_center_strict A f hf hF (hBU f hf')⟩)))
  · have hS : a.card+b.card ≤ 5 := by omega
    have hCases : (a.card=1∧b.card=2)∨(a.card=1∧b.card=3)∨(a.card=1∧b.card=4)∨
      (a.card=2∧b.card=1)∨(a.card=2∧b.card=2)∨(a.card=2∧b.card=3)∨
      (a.card=3∧b.card=1)∨(a.card=3∧b.card=2)∨(a.card=4∧b.card=1) := by omega
    rcases hCases with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
    · have ⟨f,hf⟩ := Finset.card_eq_one.mp ha
      have H := C.symm.two_one_margin T A d c Q K ht hs hli hmin hb ha (by omega)
        hR hF hBU hAU hBW
      have HC := hSmall 1 2 ha hb
      rw [HC]
      norm_num at H ⊢
      change ob+oa+rq+rk ≤ _ at H
      exact Or.inl (by dsimp [oa,ob,rk,rq,res,ν] at *; linarith only [H,hRes])
    · have ⟨f,hf⟩ := Finset.card_eq_one.mp ha
      have hu : f∈a := hf.symm ▸ Finset.mem_singleton_self f
      have HH := C.four_star_margin A T c d K Q hs ht hli hmin f hf hb hR (hAU f hu) hBU hBW
      dsimp only at HH
      have HC := hSmall 1 3 ha hb
      rw [HC]; norm_num
      rcases HH with HX|⟨hRank,hLeaves,HX⟩
      · exact Or.inl (by change (2:ℝ)/20000 ≤ 2-(oa+ob+rk+rq-res) at HX; linarith only [HX])
      · exact Or.inr ⟨Or.inl (Or.inl ⟨f,hf,hb,hRank,hLeaves⟩),by change 0 ≤ (2:ℝ)-(oa+ob+rk+rq-res) at HX; linarith only [HX]⟩
    · have ⟨f,hf⟩ := Finset.card_eq_one.mp ha
      have hu : f∈a := hf.symm ▸ Finset.mem_singleton_self f
      have HX := C.five_star_margin A T c d K Q hs ht hmin f hf hb hR (hAU f hu) hBU hBW
      have HC := hSmall 1 4 ha hb
      rw [HC]; norm_num
      exact Or.inl (by simpa using HX)
    · have H := C.two_one_margin A T c d K Q hs ht hli hmin ha hb (by omega) hF hR hAU hBU hAW
      have HC := hSmall 2 1 ha hb
      rw [HC]
      norm_num at H ⊢
      change oa+ob+rk+rq ≤ _ at H
      exact Or.inl (by dsimp [oa,ob,rk,rq,res,ν] at *; linarith only [H,hRes])
    · have H := C.two_two_margin A T c d K Q hs ht hli hmin ha hb (by omega) hF hR hAU hBU hAW hBW
      have HC := hSmall 2 2 ha hb
      rw [HC]
      norm_num at H ⊢
      change oa+ob+rk+rq ≤ _ at H
      exact Or.inl (by dsimp [oa,ob,rk,rq,res,ν] at *; linarith only [H,hRes])
    · have H := C.two_three_margin A T c d K Q hs ht hli hmin ha hb (by omega) hR hAU hAW
      have HC := hSmall 2 3 ha hb
      rw [HC]
      norm_num at H ⊢
      change oa+ob+rk+rq ≤ _ at H
      exact Or.inl (by dsimp [oa,ob,rk,rq,res,ν] at *; linarith only [H,hRes])
    · have ⟨f,hf⟩ := Finset.card_eq_one.mp hb
      have hu : f∈b := hf.symm ▸ Finset.mem_singleton_self f
      have HH := C.symm.four_star_margin T A d c Q K ht hs hli hmin f hf ha hF (hBU f hu) hAU hAW
      dsimp only at HH
      rw [hResSwap] at HH
      have HC := hSmall 3 1 ha hb
      rw [HC]; norm_num
      rcases HH with HX|⟨hRank,hLeaves,HX⟩
      · exact Or.inl (by change (2:ℝ)/20000 ≤ 2-(ob+oa+rq+rk-res) at HX; dsimp [oa,ob,rk,rq,res,ν] at *; linarith only [HX])
      · change 0 ≤ 2-(ob+oa+rq+rk-res) at HX
        exact Or.inr ⟨Or.inl (Or.inr ⟨f,hf,ha,hRank,hLeaves⟩),by dsimp [oa,ob,rk,rq,res,ν] at *; linarith only [HX]⟩
    · have H := C.symm.two_three_margin T A d c Q K ht hs hli hmin hb ha (by omega) hF hBU hBW
      have HC := hSmall 3 2 ha hb
      rw [HC]
      norm_num at H ⊢
      change ob+oa+rq+rk ≤ _ at H
      exact Or.inl (by dsimp [oa,ob,rk,rq,res,ν] at *; linarith only [H,hRes])
    · have ⟨f,hf⟩ := Finset.card_eq_one.mp hb
      have hu : f∈b := hf.symm ▸ Finset.mem_singleton_self f
      have HX := C.symm.five_star_margin T A d c Q K ht hs hmin f hf ha hF (hBU f hu) hAU hAW
      dsimp only at HX
      rw [hResSwap] at HX
      have HC := hSmall 4 1 ha hb
      rw [HC]; norm_num
      change (3:ℝ)/20000 ≤ 3-(ob+oa+rq+rk-res) at HX
      exact Or.inl (by dsimp [oa,ob,rk,rq,res,ν] at *; linarith only [HX])

#print axioms GainCleanComponent.actual_small_nonboundary_margin
end
end FKS
