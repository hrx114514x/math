import Suite.MatroidV22SparseEqualityCharges
import Suite.MatroidV22SparseExactEndpoint

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Exact Sparse Corollary 4 on the positive-price, positive-weight
restriction: actual equal-price intersecting groups with mass d,
and without residual clipping or pivot contraction. -/
theorem sparse_literal_equality_groups
    (M : SparseExactModel E C B) (d : ℕ) (hd : 10^10≤d+1)
    (hK : Fintype.card C=d+1) (x q : E→ℝ) (hx : x∈commonRankSet M.r)
    (hxP : ∀ e,0<x e) (hq : ∀ e,0<q e)
    (hOpt : ∀ S,commonRankIndependent M.r S → rankLoad q S≤1)
    (hValue : Critical.objective q x=d) :
    ∃ (S : Finset E) (Q : E→Finset E),
      commonRankIndependent M.r S ∧
      Finset.univ=S.biUnion Q ∧ Set.PairwiseDisjoint (↑S : Set E) Q ∧
      (∀ g∈S,rankLoad x (Q g)=d) ∧
      (∀ g∈S,∀ e∈Q g,q e=q g) ∧
      (∀ g∈S,∀ e∈Q g,∀ a∈Q g,∃ c,M.r c {e,a}≤1) := by
  classical
  let k : ℝ := (d:ℝ)+1
  have hk : (10^10:ℝ)≤k := by dsimp [k]; exact_mod_cast hd
  have hK' : (Fintype.card C:ℝ)=k := by dsimp [k]; exact_mod_cast hK
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hX : 0<rankLoad x Finset.univ := by
    have hNon : Nonempty E := by
      apply Classical.byContradiction
      intro h
      letI : IsEmpty E := not_nonempty_iff.mp h
      have hz : Critical.objective q x=0 := by simp [Critical.objective]
      rw [hValue] at hz
      linarith only [hd0,hz]
    exact Finset.sum_pos (fun e _ => hxP e) ⟨Classical.choice hNon,Finset.mem_univ _⟩
  have hBox (e : E) : 0≤x e ∧ x e≤1 := by
    refine ⟨(hxP e).le,?_⟩
    let c := Classical.choice (inferInstance : Nonempty C)
    have hh := hx.2 c {e}
    rw [M.hr.singleton c e] at hh
    simpa [rankLoad] using hh
  obtain ⟨w,hw,hMarg⟩ := sparse_exact_weighted_fractional_ryser M d hd hK x hx
  have hMean : (∑ m : Finset E,w m*Critical.matchingScore q m)=1 := by
    rw [Critical.mean_matchingScore]
    have hh : Critical.objective q (Critical.marginal w)=(Critical.objective q x)/(d:ℝ) := by
      unfold Critical.objective
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      rw [hMarg e,mul_div_assoc]
    rw [hh,hValue,div_self hd0.ne']
  have hSupp (m : Finset E) (hm : 0<w m) : rankLoad q m=1 := by
    refine le_antisymm (hOpt m (hw.2.2 m hm)) ?_
    apply le_of_not_gt
    intro hn
    have hLt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Finset E)))
      (f := fun S => w S*Critical.matchingScore q S) (g := fun S => w S*(1:ℝ))
      (fun S _ => by
        by_cases hp : 0<w S
        · exact mul_le_mul_of_nonneg_left (hOpt S (hw.2.2 S hp)) (hw.1 S)
        · have hh : w S=0 := le_antisymm (le_of_not_gt hp) (hw.1 S)
          simp [hh]) ⟨m,Finset.mem_univ _,mul_lt_mul_of_pos_left hn hm⟩
    rw [hMean,← Finset.sum_mul,hw.2.1,one_mul] at hLt
    exact (lt_irrefl _) hLt
  let U := (Finset.univ : Finset (Finset E)).filter (fun A => 0<w A)
  let Ω := {A // A∈U}
  letI : Fintype Ω := Fintype.ofFinset U (fun _ => Iff.rfl)
  let S (o : Ω) := o.val
  let μ (o : Ω) := w o.val
  have hYzero (I : Finset E) (hI : I∉U) : w I=0 := le_antisymm (le_of_not_gt (fun hh =>
    hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))) (hw.1 I)
  have hMass : ∑ o : Ω,μ o=1 := by
    rw [← Finset.attach_eq_univ (s := U)]
    change (∑ o∈U.attach,w o.val)=1
    rw [Finset.sum_attach U w]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun I _ hI => hYzero I hI)).trans hw.2.1
  have hM (a : E) : (∑ o∈Finset.univ.filter (fun o => a∈S o),μ o)=x a/(k-1) := by
    rw [Finset.sum_filter,← Finset.attach_eq_univ (s := U)]
    change (∑ o∈U.attach,(fun I : Finset E => if a∈I then w I else 0) o.val)=_
    rw [Finset.sum_attach U (fun I : Finset E => if a∈I then w I else 0)]
    have hh := (Finset.sum_subset (Finset.subset_univ _) (fun I _ hI => by rw [hYzero I hI]; split <;> rfl)).trans
      (hMarg a)
    simpa [k] using hh
  have hS (o : Ω) : commonRankIndependent M.r (S o) := hw.2.2 o.val (Finset.mem_filter.mp o.property).2
  have hSO (o : Ω) (T : Finset E) (hT : commonRankIndependent M.r T) :
      rankLoad q T≤rankLoad q (S o) := (hOpt T hT).trans_eq (hSupp o.val (Finset.mem_filter.mp o.property).2).symm
  let ord := sparseActualOrdinary M.part M.loc
  have hOrd (c : C) (b : B) (ho : ord (c,b)) (T : Finset E) (hT : ∀ e∈T,M.part c e=b) :
      M.loc (c,b) T≤1 := (M.mono (c,b) (show T⊆Finset.univ.filter (fun a => M.part c a=b) from
        fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT e he⟩)).trans ho
  have hExc (a : E) := M.sparse a
  simp_rw [hK'] at hExc
  have hFine (o : Ω) := sparse_literal_fine_sample_construct M.r M.hr M.part M.loc
    M.sum M.zero M.mono M.submod M.card d hd hK x hBox hx.2 q hq (S o) (hS o) (hSO o) hExc
  let data (o : Ω) := (hFine o).choose
  have hCheap (o : Ω) : 0≤(data o).cheap := by
    obtain ⟨z,Q,B',hz,hPart,hDis,hQB,hQ,hMeet,hUp,hD,hCheap⟩ := (hFine o).choose_spec
    change 0≤((hFine o).choose).cheap
    rw [hCheap]
    exact Finset.sum_nonneg (fun g _ => Finset.sum_nonneg (fun e _ => (hxP e).le))
  have hZero := sparse_literal_equality_zero_samples M.r M.hr M.part M.loc
    M.sum M.zero ord hOrd x q (fun e => (hxP e).le) hx.2 hX k hk hK'
    μ (fun o => hw.1 o.val) hMass S hS hM data hCheap
  have hO : ∃ o,0<μ o := by
    by_contra! hn
    have hZ : ∀ o,μ o=0 := fun o => le_antisymm (hn o) (hw.1 o.val)
    simp [hZ] at hMass
  obtain ⟨o,ho⟩ := hO
  obtain ⟨hP,_,hD0,hB0⟩ := hZero o ho
  obtain ⟨z,Q,B',hz,hPart,hDis,hQB,hQ,hMeet,hUp,hD,hB⟩ := (hFine o).choose_spec
  change ((hFine o).choose).P=∅ at hP
  have hLoss : rankLoad x Finset.univ-rankLoad z Finset.univ≤0 := by
    have hL := hz.loss
    rw [hP] at hL
    apply hL.trans
    unfold sparseLiteralSlack
    dsimp only
    apply Finset.sum_nonpos
    intro p hp
    simp only [Finset.filter_empty,M.zero,Nat.cast_zero,zero_sub,neg_nonpos]
    exact Finset.sum_nonneg (fun e _ => (hxP e).le)
  have hAgree (a : E) : z a=x a := by
    have hh : x a-z a≤rankLoad x Finset.univ-rankLoad z Finset.univ := by
      unfold rankLoad
      rw [← Finset.sum_sub_distrib]
      simpa using (Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => x e-z e)
        (Finset.subset_univ ({a}:Finset E)) (fun e _ _ => sub_nonneg.mpr (hz.box e).2))
    exact le_antisymm (hz.box a).2 (sub_nonpos.mp (hh.trans hLoss))
  have hSum (A : Finset E) : rankLoad z A=rankLoad x A :=
    Finset.sum_congr rfl (fun a _ => hAgree a)
  have hClosure : sparseLiteralClosure M.r (∅:Finset E)=∅ := by
    ext a
    constructor
    · intro ha
      obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp ha
      simp [actualRankClosure,M.hr.zero,M.hr.singleton] at hc
    · intro ha
      exact (Finset.not_mem_empty a ha).elim
  rw [hP,Finset.sdiff_empty] at hDis hQ hMeet hUp hD hB
  rw [hP,hClosure,Finset.sdiff_empty,Finset.sdiff_empty] at hPart
  have hB' (g : E) (hg : g∈S o) : B' g=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro h
    have hp : 0<rankLoad x (B' g) := Finset.sum_pos (fun e _ => hxP e) h
    have hh := (Finset.single_le_sum (f := fun g => rankLoad x (B' g))
      (fun j _ => Finset.sum_nonneg (fun e _ => (hxP e).le)) hg)
    change ((hFine o).choose).cheap=0 at hB0
    rw [← hB,hB0] at hh
    exact (not_lt_of_ge hh) hp
  have hQW (g : E) (hg : g∈S o) : rankLoad x (Q g)=d := by
    rw [← hSum]
    refine le_antisymm (hUp g hg) ?_
    have hh := Finset.single_le_sum (f := fun g => ((d:ℝ)-rankLoad z (Q g)))
      (fun j hj => sub_nonneg.mpr (hUp j hj)) hg
    change ((hFine o).choose).D=0 at hD0
    rw [← hD,hD0] at hh
    exact sub_nonpos.mp hh
  have hEq : (S o).biUnion (fun g => Q g∪B' g)=(S o).biUnion Q := by
    ext a
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨g,hg,ha⟩
      exact ⟨g,hg,by simpa [hB' g hg] using ha⟩
    · rintro ⟨g,hg,ha⟩
      exact ⟨g,hg,Finset.mem_union_left _ ha⟩
  refine ⟨S o,Q,hS o,hPart.trans hEq,?_,hQW,?_,?_⟩
  · intro g hg j hj hn
    have hh := hDis hg hj hn
    simpa [Function.onFun,hB' g hg,hB' j hj] using hh
  · exact fun g hg e he => (hQ g hg e he).1
  · intro g hg e he a ha
    obtain ⟨c,h⟩ := hMeet g hg e he a ha
    exact ⟨c,by simpa [finiteContractRank,M.hr.zero] using h⟩

#print axioms sparse_literal_equality_groups
end
end MatroidBounds
