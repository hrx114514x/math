import Suite.PPTV24GrowingSeedPairBranch
import Suite.PPTV24GrowingSeedLabels
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Topology
open Filter
noncomputable section
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℝ×ℝ×ℝ×(B→ℝ)

theorem seed_source_simultaneous_distinct_branches (d : B→ℝ) (dp : ∀ i,0<d i) (hd : Function.Injective d) :
    ∃ g : Sym2 B→ℝ→E,
      (∀ q,ContinuousAt (g q) 0) ∧
      (∀ q,((g q 0).2.1,(g q 0).2.2.1)=seedSourceBaseZT d q) ∧
      ∀ᶠ h in 𝓝 (0:ℝ),
        Function.Injective (fun q=>((g q h).2.1,(g q h).2.2.1)) ∧
        ∀ q, (g q h).2.2.2≠0 ∧
          growingSeedGram d (growingSeedQ d d h) h d*ᵥ
            prodVec (growingSeedChart (g q h).2.1 (g q h).2.2.1) (fun j=>(g q h).2.2.2 j)=0 := by
  have ex (q : Sym2 B) : ∃ g : ℝ→E, ContinuousAt g 0 ∧
      ((g 0).2.1,(g 0).2.2.1)=seedSourceBaseZT d q ∧
      ∀ᶠ h in 𝓝 (0:ℝ), (g h).2.2.2≠0 ∧
        growingSeedGram d (growingSeedQ d d h) h d*ᵥ
            prodVec (growingSeedChart (g h).2.1 (g h).2.2.1) (fun j=>(g h).2.2.2 j)=0 := by
    by_cases p : seedSymInf q=seedSymSup q
    · obtain ⟨g,gc,g0,ge⟩ := seed_source_singleton_branch d dp hd (seedSymInf q)
      refine ⟨g,gc,by rw [g0]; simp [seedSourceBaseZT,p],?_⟩
      filter_upwards [ge] with h hh
      refine ⟨?_,hh.2⟩
      intro f
      have n := congrFun f (seedSymInf q)
      simp only [Pi.zero_apply,hh.1,one_ne_zero] at n
    · obtain ⟨g,gc,g0,ge⟩ := seed_source_pair_branch d dp hd (seedSymInf q) (seedSymSup q) p
      refine ⟨g,gc,by rw [g0]; simp [seedSourceBaseZT,p],?_⟩
      filter_upwards [ge] with h hh
      refine ⟨?_,hh.2⟩
      intro f
      have n := congrFun f (seedSymInf q)
      simp only [Pi.zero_apply,hh.1] at n
      linarith [dp (seedSymInf q),dp (seedSymSup q)]
  choose g gc g0 ge using ex
  let zt (q : Sym2 B) (h : ℝ) := ((g q h).2.1,(g q h).2.2.1)
  have zc (q : Sym2 B) : ContinuousAt (zt q) 0 :=
    ((gc q).snd.fst).prodMk (gc q).snd.snd.fst
  have allsep : ∀ᶠ h in 𝓝 (0:ℝ), ∀ q r, q≠r → zt q h≠zt r h := by
    rw [Filter.eventually_all]
    intro q
    rw [Filter.eventually_all]
    intro r
    by_cases e : q=r
    · simp [e]
    · have e0 : zt q 0≠zt r 0 := by
        intro e'
        change ((g q 0).2.1,(g q 0).2.2.1)=((g r 0).2.1,(g r 0).2.2.1) at e'
        rw [g0 q,g0 r] at e'
        exact e (seedSourceBaseZT_injective d dp hd e')
      filter_upwards [(zc q).ne_iff_eventually_ne (zc r) |>.mp e0] with h h'
      exact fun _=>h'
  refine ⟨g,gc,g0,?_⟩
  filter_upwards [allsep,Filter.eventually_all.mpr ge] with h sep ker
  exact ⟨fun q r e=>by by_contra h'; exact sep q r h' e,ker⟩

theorem seed_source_positive_h_distinct_zeros (d : B→ℝ) (dp : ∀ i,0<d i) (hd : Function.Injective d) :
    ∃ h : ℝ, 0<h ∧ ∃ z t : Sym2 B→ℝ, ∃ y : Sym2 B→B→ℝ,
      Function.Injective (fun q=>(z q,t q)) ∧
      ∀ q, y q≠0 ∧
        growingSeedGram d (growingSeedQ d d h) h d*ᵥ
          prodVec (growingSeedChart (z q) (t q)) (fun j=>y q j)=0 := by
  obtain ⟨g,_,_,ge⟩ := seed_source_simultaneous_distinct_branches d dp hd
  have H : ∀ᶠ h in 𝓝[Set.Ioi (0:ℝ)] 0,
    0<h ∧ Function.Injective (fun q=>((g q h).2.1,(g q h).2.2.1)) ∧
      ∀ q, (g q h).2.2.2≠0 ∧ growingSeedGram d (growingSeedQ d d h) h d*ᵥ
        prodVec (growingSeedChart (g q h).2.1 (g q h).2.2.1) (fun j=>(g q h).2.2.2 j)=0 := by
    filter_upwards [self_mem_nhdsWithin,ge.filter_mono nhdsWithin_le_nhds] with h h0 e
    exact ⟨h0,e⟩
  obtain ⟨h,h0,hi,hk⟩ := H.exists
  exact ⟨h,h0,(fun q=>(g q h).2.1),(fun q=>(g q h).2.2.1),(fun q=>(g q h).2.2.2),hi,hk⟩

#print axioms seed_source_positive_h_distinct_zeros
end
end LeanSuite.PPTSlot
