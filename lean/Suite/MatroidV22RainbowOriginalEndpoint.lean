import Suite.MatroidV22RainbowSample
import Suite.MatroidV22RainbowExtremeDensity
import Suite.MatroidV22RainbowCriticalLaw
import Suite.MatroidV22RainbowSmallPivotLedger
import Suite.MatroidV22RainbowExpectedDeficit
import Suite.MatroidV22RainbowTerminal

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- The original rainbow manuscript at its actual one-percent threshold:
an explicit O(k⁻²) remainder for the exact common-independent law hull. -/
theorem sparse_rainbow_original_rank_inclusion
    (M : SparseRainbowModel E C B) (d : ℕ) (hd : 1000≤d+1)
    (hK : Fintype.card C=d+1) :
    ∀ x∈commonRankSet M.r,
      (fun e => x e/((d:ℝ)+7000/((d:ℝ)+1)^2))∈Critical.LawHull (commonRankIndependent M.r) := by
  classical
  intro x hx
  apply Classical.byContradiction
  intro hf
  let k : ℝ := (d:ℝ)+1
  let H := k/100
  let β := (d:ℝ)+7000/k^2
  have hk : (1000:ℝ)≤k := by dsimp [k]; exact_mod_cast hd
  have hK' : (Fintype.card C:ℝ)=k := by dsimp [k]; exact_mod_cast hK
  have hk0 : 0<k := by linarith
  have hH : 2≤H := (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr (by linarith only [hk])
  have hβ : 0<β := by dsimp [β]; positivity
  obtain ⟨J,hDJ,hFJ,N,y,τ,q,p,hExt,hτ,hY,hq,hLaw,hVal,hMarg,hOpt,hSupp⟩ :=
    sparse_rainbow_critical_extreme_law_of_failure M β hβ ⟨x,hx,hf⟩
  letI : Fintype J := hFJ
  letI : DecidableEq J := hDJ
  have hy := hExt.1
  have hτ0 : 0<τ := hβ.trans hτ
  have hdτ : (d:ℝ)≤τ := le_trans (le_add_of_nonneg_right (by positivity)) hτ.le
  let X := rankLoad y Finset.univ
  have hX : 0<X := by
    apply lt_of_not_ge
    intro hn
    have hy0 (a : J) : y a=0 := by
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := y) (Finset.subset_univ ({a}:Finset J))
        (fun b _ _ => hy.1 b)
      have hle : y a≤X := by simpa [rankLoad] using hh
      exact le_antisymm (hle.trans hn) (hy.1 a)
    have h := hVal
    simp [Critical.objective,hy0] at h
    linarith only [h,hτ0]
  let U := (Finset.univ : Finset (Finset J)).filter (fun A => 0<p A)
  let Ω := {A // A∈U}
  letI : Fintype Ω := Fintype.ofFinset U (fun _ => Iff.rfl)
  let S (o : Ω) := o.val
  let μ (o : Ω) := p o.val
  have hμ (o : Ω) : 0≤μ o := hLaw.1 o.val
  have hZ (I : Finset J) (hI : I∉U) : p I=0 := le_antisymm (le_of_not_gt (fun hh =>
    hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))) (hLaw.1 I)
  have hMass : ∑ o : Ω,μ o=1 := by
    rw [← Finset.attach_eq_univ (s := U)]
    change (∑ o∈U.attach,p o.val)=1
    rw [Finset.sum_attach U p]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun I _ hI => hZ I hI)).trans hLaw.2.1
  have hM (a : J) : (∑ o∈Finset.univ.filter (fun o => a∈S o),μ o)=y a/τ := by
    rw [Finset.sum_filter,← Finset.attach_eq_univ (s := U)]
    change (∑ o∈U.attach,(fun I : Finset J => if a∈I then p I else 0) o.val)=_
    rw [Finset.sum_attach U (fun I : Finset J => if a∈I then p I else 0)]
    have hh := Finset.sum_subset (f := fun I : Finset J => if a∈I then p I else 0)
      (Finset.subset_univ U) (fun I _ hI => by
        change (if a∈I then p I else 0)=0
        rw [hZ I hI]; split <;> rfl)
    exact hh.trans (hMarg a)
  have hS (o : Ω) : commonRankIndependent N.r (S o) := hLaw.2.2 o.val (Finset.mem_filter.mp o.property).2
  have hSO (o : Ω) (T : Finset J) (hT : commonRankIndependent N.r T) :
      rankLoad q T≤rankLoad q (S o) :=
    (hOpt T hT).trans_eq (hSupp o.val (Finset.mem_filter.mp o.property).2).symm
  have hVar := sparse_rainbow_actual_variance_budget N.r N.hr y q hy hq S hS hSO τ μ hμ hMass hM
    (by rw [hK']; linarith) (sparse_rainbow_extreme_density N.r N.hr y hExt hY)
    (by rw [hK']; dsimp [k]; linarith)
  rw [hK'] at hVar
  let V := ∑ e : J,(k*y e-1)^2
  let br := sparseBrackets τ μ
  let s (o : Ω) := sparseRainbowClosureSlack N.r (S o) y
  let m (o : Ω) := sparseRainbowExtraBlockMass N.r (S o) y
  change br (fun o => s o+m o)≤X/k ∧ V≤2*X ∧ (∑ e : J,y e^2)≤X/(k-1) at hVar
  obtain ⟨hsm,hV,hSq⟩ := hVar
  let ord := sparseActualOrdinary N.part N.loc
  have hExc (a : J) : ((Finset.univ.filter (fun p : C×B => N.part p.1 a=p.2 ∧ ¬ord p)).card:ℝ)≤k/100 := by
    rw [← hK']
    exact N.sparse a
  have hSample (o : Ω) := sparse_rainbow_actual_sample N.r N.hr N.part N.loc
    N.sum N.zero N.mono N.submod N.card (S o) (hS o) y q hy hq (hSO o) d hd hK hExc
  choose A anchor w hRows hAnchor hw hWloss hPoint using hSample
  let P (o : Ω) := (S o).filter (fun f => rankLoad (w o) (A o f)<k-4*H)
  let D (o : Ω) := sparseRainbowAnchorDeficit N.r N.part ord (S o) y (w o) q
  let sP (o : Ω) := sparseRainbowClosureSlack N.r (P o) y
  have hD := sparse_rainbow_expected_actual_deficit N.r N.hr N.part N.loc
    N.sum N.zero N.mono N.submod y q hy S hS hSO w hw hWloss τ hτ0 μ hμ hM
  change br D≤2*br s+4*br m at hD
  have hs0 : 0≤br s := mul_nonneg hτ0.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (by
    apply Finset.sum_nonneg
    intro c _
    have hh := hy.2 c (actualRankClosure (N.r c) (S o))
    rw [actualRankClosure_rank (N.r c) (N.hr.mono c) (N.hr.submod c),hS o c] at hh
    exact sub_nonneg.mpr hh)))
  change sparseBrackets τ μ (fun o => s o+m o)≤X/k at hsm
  rw [sparseBrackets_add] at hsm
  change br s+br m≤X/k at hsm
  have hDB : br D≤4*X/k := by
    have he : 4*X/k=4*(X/k) := by ring
    rw [he]
    linarith only [hsm,hs0,hD]
  have hOrdCount (f : J) :
      k-H≤(((Finset.univ : Finset C).filter (fun c => ord (c,N.part c f))).card:ℝ) := by
    let T := (Finset.univ : Finset C).filter (fun c => ¬ord (c,N.part c f))
    let φ (c : C) := (c,N.part c f)
    have hSub : T.image φ⊆(Finset.univ : Finset (C×B)).filter (fun p => N.part p.1 f=p.2 ∧ ¬ord p) := by
      intro p hp
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,(Finset.mem_filter.mp hc).2⟩
    have h := Finset.card_le_card hSub
    rw [Finset.card_image_of_injective _ (fun c j h => congrArg Prod.fst h)] at h
    have hT : (T.card:ℝ)≤H := (by exact_mod_cast h : (T.card:ℝ)≤_).trans (hExc f)
    have hComp := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset C))
      (fun c => ord (c,N.part c f))
    have hc' : (((Finset.univ : Finset C).filter (fun c => ord (c,N.part c f))).card:ℝ)+(T.card:ℝ)=k := by
      rw [← hK']
      exact_mod_cast (hComp.trans Finset.card_univ)
    linarith only [hT,hc']
  have hLocalCap (o : Ω) (f : J) (hf : f∈S o) (c : C) (hc : ord (c,N.part c f)) :
      y f+rankLoad y ((A o f).filter (fun a => anchor o a=c))≤1 := by
    let T := (A o f).filter (fun a => anchor o a=c)
    have hE : T=sparseRainbowAnchorRow N.r N.part ord (S o) q f c := hRows o f hf c
    have hn : f∉T := by
      intro hh; rw [hE] at hh
      exact (Finset.mem_filter.mp hh).2.1 hf
    have hSub : insert f T⊆sparseOrdinaryFiber N.part ord c f := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact (sparse_mem_ordinary_fiber N.part ord _ _ _).mpr ⟨hc,rfl⟩
      · rw [hE] at ha; exact (Finset.mem_filter.mp ha).1
    have hO (c : C) (b : B) (h : ord (c,b)) (T : Finset J) (hT : ∀ a∈T,N.part c a=b) :
        N.loc (c,b) T≤1 := (N.mono (c,b) (show T⊆Finset.univ.filter (fun e => N.part c e=b) from
          fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT a ha⟩)).trans h
    have h := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => hy.1 e)).trans
      (sparse_ordinary_fiber_unit N.r N.part N.loc N.sum N.zero ord hO y hy.2 c f)
    change (∑ e∈insert f T,y e)≤1 at h
    rw [Finset.sum_insert hn] at h
    exact h
  have hDD (o : Ω) : (∑ f∈S o,∑ c∈Finset.univ.filter (fun c => ord (c,N.part c f)),
      (1-y f-rankLoad (w o) ((A o f).filter (fun a => anchor o a=c))))=D o := by
    unfold D sparseRainbowAnchorDeficit sparseOrdinaryRows
    simp only [Finset.sum_filter]
    let pay (i : J×C) : ℝ := if ord (i.2,N.part i.2 i.1) then
      1-y i.1-rankLoad (w o) (sparseRainbowAnchorRow N.r N.part ord (S o) q i.1 i.2) else 0
    have hPay := Finset.sum_product (S o) (Finset.univ : Finset C) pay
    refine Eq.trans ?_ hPay.symm
    apply Finset.sum_congr rfl
    intro f hf
    apply Finset.sum_congr rfl
    intro c _
    unfold pay
    rw [hRows o f hf c]
  have hPledger := sparse_rainbow_small_pivot_ledger k H τ hk0 hH le_rfl hτ0 y
    (fun e => ⟨hy.1 e,by
      let c : C := Classical.choice inferInstance
      have hh := hy.2 c {e}
      rw [N.hr.singleton c e] at hh
      simpa [rankLoad] using hh⟩)
    μ hμ S hM A anchor (fun f c => ord (c,N.part c f)) w hOrdCount hAnchor
    (fun o f hf c hc => by
      have h := Finset.sum_le_sum (s := (A o f).filter (fun e => anchor o e=c)) (fun e _ => (hw o e).2)
      exact (add_le_add_left h (y f)).trans (hLocalCap o f hf c hc))
  dsimp only at hPledger
  simp_rw [hDD] at hPledger
  let b := br (fun o => ((P o).card:ℝ))
  change b≤br D/(2*H)+4*V/(k*H) at hPledger
  have hb : b≤1000*X/k^2 := by
    have hDen : 0<k*H := mul_pos hk0 (by linarith)
    have hh := add_le_add (div_le_div_of_nonneg_right hDB (by linarith : 0≤2*H))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (show (0:ℝ)≤4 by norm_num)) hDen.le)
    apply hPledger.trans (hh.trans_eq ?_)
    dsimp [H]
    field_simp [hk0.ne'] <;> ring
  have hsP0 : 0≤br sP := mul_nonneg hτ0.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (by
    apply Finset.sum_nonneg
    intro c _
    have hh := hy.2 c (actualRankClosure (N.r c) (P o))
    have hi := independent_rank_subsets (N.r c) (N.hr.cardLe c) (N.hr.step c)
      (S o) (P o) (Finset.filter_subset _ _) (hS o c)
    rw [actualRankClosure_rank (N.r c) (N.hr.mono c) (N.hr.submod c),hi] at hh
    exact sub_nonneg.mpr hh)))
  have hsP : br sP≤k*b := by
    have hh := sparseBrackets_mono τ hτ0.le μ hμ sP (fun o => k*((P o).card:ℝ)) (fun o => by
      unfold sP sparseRainbowClosureSlack
      calc
        _ ≤ ∑ _c : C,((P o).card:ℝ) := Finset.sum_le_sum (fun c _ => sub_le_self _
          (Finset.sum_nonneg (fun a _ => hy.1 a)))
        _ = _ := by simp [nsmul_eq_mul,hK'])
    simpa only [sparseBrackets_mul] using hh
  have hD0 : 0≤br D := mul_nonneg hτ0.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (by
    rw [← hDD]
    apply Finset.sum_nonneg
    intro f hf
    apply Finset.sum_nonneg
    intro c hc
    have hh := hLocalCap o f hf c (Finset.mem_filter.mp hc).2
    have h := Finset.sum_le_sum (s := (A o f).filter (fun a => anchor o a=c)) (fun a _ => (hw o a).2)
    change rankLoad (w o) ((A o f).filter (fun a => anchor o a=c))≤
      rankLoad y ((A o f).filter (fun a => anchor o a=c)) at h
    linarith only [hh,h])))
  have hb0 : 0≤b := mul_nonneg hτ0.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (by positivity)))
  have hPoint' (o : Ω) := hPoint o
  have hSq' : (∑ e : J,y e^2)≤X/(d:ℝ) := by
    have hkd : k-1=(d:ℝ) := by dsimp [k]; ring
    simpa only [hkd] using hSq
  have hEdge := sparse_rainbow_signed_charge y hy.1 (d:ℝ) H τ
    (by exact_mod_cast (show 1<d by omega)) hτ0 μ hμ hMass S P (fun _ => Finset.filter_subset _ _) hM hSq'
    D sP hPoint'
  let u := br (fun o => (D o+sP o)/(k-4*H))
  have hu : u=(br D+br sP)/(k-4*(k/100)) := by
    unfold u br
    simp_rw [H,div_eq_inv_mul,sparseBrackets_mul,sparseBrackets_add]
  have hkd : (d:ℝ)=k-1 := by dsimp [k]; ring
  change (τ-(d:ℝ))*X≤b+b/((d:ℝ)-1)+(d:ℝ)/((d:ℝ)-1)*u at hEdge
  rw [hkd,show k-1-1=k-2 by ring] at hEdge
  have hBound := sparse_rainbow_terminal_bound k τ X b (br D) (br sP) u hk hX hb0 hD0 hsP0 hb hDB hsP hu hEdge
  have hBound' : τ≤β := by dsimp only [β]; rw [hkd]; exact hBound
  exact (not_lt_of_ge hBound') hτ

#print axioms sparse_rainbow_original_rank_inclusion
end
end MatroidBounds
