import Suite.MatroidV22SparseLiteralSample
import Suite.MatroidV22SparseQuantitativeLedger
import Suite.MatroidV10SparsePressureAccounting
import Suite.MatroidV10SparsePressureReversal
import Suite.MatroidV10SparseExpectedAccounting

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B Ω : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype Ω]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Exact Sparse §§7–8: reverse the genuine ordered ordinary incidences
under exact marginals, and combine the resulting pressure with the
per-realization ledger. -/
theorem sparse_literal_stability_loss_budget
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (x q : E→ℝ) (hx : ∀ e,0≤x e) (hX : ∀ c T,rankLoad x T≤r c T)
    (hXpos : 0<rankLoad x Finset.univ)
    (k τ : ℝ) (hk : 10^10≤k) (hK : (Fintype.card C:ℝ)=k)
    (hτ : 0<τ) (hτk : τ≤k) (hClose : k-τ≤2)
    (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω,μ o=1) (S : Ω→Finset E)
    (hSelected : ∀ o c,r c (S o)=(S o).card)
    (hMarg : ∀ e,(∑ o∈Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ)
    (D : ∀ o,SparseLiteralSample r part ordinary x q k (S o)) :
    let b := sparseBrackets τ μ (fun o => (((D o).P).card:ℝ))
    let R := sparseBrackets τ μ (fun o => (D o).R)
    let D' := sparseBrackets τ μ (fun o => (D o).D)
    b≤10^6/k*(R+D') ∧ (4/1000)*(R+D')≤(k-1-τ)*rankLoad x Finset.univ := by
  classical
  let P (o : Ω) := (D o).P
  let G (o : Ω) := S o\P o
  let U (o : Ω) := sparseLiteralClosure r (P o)
  let R₀ (o : Ω) := (D o).R
  let Δ (o : Ω) := (D o).D
  let B' (o : Ω) := (D o).cheap
  let ℓ := sparsePricePressure part ordinary x (fun f a => q a<q f)
  let u := sparsePricePressure part ordinary x (fun f a => q f<q a)
  let K := Finset.univ.filter (fun e => 3*(k/1000)≤ℓ e)
  let F (f : Ω→ℝ) := sparseBrackets τ μ f
  let b := F (fun o => ((P o).card:ℝ))
  let R := F R₀
  let DD := F Δ
  have hk0 : 0<k := by linarith
  have hRnonneg : 0≤R := mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (D o).R_nonneg))
  have hD : 0≤DD := mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (D o).D_nonneg))
  have hU0 (e : E) : 0≤u e := sparse_pressure_nonnegative part ordinary x hx _ e
  have hMax (e : E) : u e≤k :=
    (sparse_pressure_bound r part loc hR h0 ordinary hOrd x hx hX _ e).trans_eq hK
  have hKP (e : E) : e∈K ↔ 3*(k/1000)≤ℓ e := by simp [K]
  have hFew (o : Ω) : ((P o\K).card:ℝ)≤R₀ o/(k/1000) := (D o).few K hKP
  have hCheap := (sparse_hot_pressure_expected_charge k τ hk0 hτ hτk x u hU0 μ hμ hμ1 S P hMarg R₀ B'
    (fun o => (D o).hot) (fun o => (D o).exp_sum) (fun o => (D o).cheap_le)).2
  have hMass := sparse_pressure_set_mass_lower τ (k/1000) hτ (by positivity)
    x K μ hμ S P (fun o => (D o).sub) hMarg R₀ hFew
  have hOut : F (fun o => rankLoad x (K\U o))≤1000*DD+4*R := by
    have hh := sparseBrackets_mono τ hτ.le μ hμ _ _ (fun o => (D o).outside_le K hKP)
    rw [sparseBrackets_add,sparseBrackets_mul] at hh
    linarith only [hh,hCheap]
  have hEq11 := sparse_pressure_equation_eleven k τ 2 hk0 hτ hτk hClose x hx K μ hμ hμ1 P U R DD hRnonneg
    hMass hOut (fun o => (D o).closure_le)
  let outer := sparsePricePressure part ordinary x (fun f a => q a<q f ∧ a∉K)
  let inner (e : E) := ∑ a∈K.filter (fun a => q a<q e),x a*sparseOrdinaryMultiplicity part ordinary e a
  have hOuter : F (fun o => rankLoad outer (P o∩K))≤2*b+1005*R+1000*DD := by
    have hh := sparseBrackets_mono τ hτ.le μ hμ _ _ (fun o =>
      (sparse_literal_outer_price_pressure r hr part loc hR h0 ordinary hOrd (P o) K
        (fun c => independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) (S o) (P o)
          (D o).sub (by
            -- The sample structure is constructed from a selected set;
            -- independence is carried explicitly in the application.
            exact hSelected o c)) x q hx).trans
        (add_le_add_left (D o).overlap_le _))
    rw [sparseBrackets_add] at hh
    linarith only [hh,hEq11]
  have hIN0 (e : E) : 0 ≤ inner e := Finset.sum_nonneg (fun a _ =>
    mul_nonneg (hx a) (by unfold sparseOrdinaryMultiplicity; positivity))
  have hBetween : F (fun o => rankLoad inner (P o∩K))≤
      ∑ a∈K,x a*(∑ e∈K.filter (fun e => q a<q e),x e*sparseOrdinaryMultiplicity part ordinary a e) := by
    have hh := sparseBrackets_mono τ hτ.le μ hμ
      (fun o => rankLoad inner (P o∩K)) (fun o => rankLoad inner (S o∩K))
      (fun o => Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_inter (D o).sub Finset.Subset.rfl)
        (fun e _ _ => hIN0 e))
    exact hh.trans_eq (sparse_pressure_reverse_exact K x q (sparseOrdinaryMultiplicity part ordinary)
      (sparse_ordinary_multiplicity_symm part ordinary) S μ τ hτ.ne' hMarg)
  have hInner' : F (fun o => rankLoad inner (P o∩K))≤∑ e∈K,x e*u e := by
    apply hBetween.trans
    apply Finset.sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left _ (hx a)
    unfold u
    rw [sparse_pressure_exact_multiplicity_formula part ordinary x (fun f e => q f<q e)]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => mul_nonneg (hx e) (by
      unfold sparseOrdinaryMultiplicity; positivity))
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  have hInside : F (fun o => rankLoad inner (P o∩K))≤2*R+500*DD := by
    have hh : ∀ o,rankLoad u (S o∩K)≤2*R₀ o+500*Δ o := by
      intro o
      have hPart : (P o∩K)∪(G o∩K)=S o∩K := by
        ext a
        simp only [G,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
        have hp : a∈P o → a∈S o := fun ha => (D o).sub ha
        tauto
      have hDis : Disjoint (P o∩K) (G o∩K) := Finset.disjoint_left.mpr
        (fun a ha hb => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).2 (Finset.mem_inter.mp ha).1)
      have h1 : rankLoad u (P o∩K)≤2*R₀ o :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun e _ _ => hU0 e)).trans (D o).exp_sum
      have h2 : rankLoad u (G o∩K)≤k*((G o∩K).card:ℝ) := by
        unfold rankLoad
        exact (Finset.sum_le_sum (fun e _ => hMax e)).trans_eq (by simp [mul_comm])
      have hKpos : 0<2*(k/1000) := by positivity
      have hCount := (le_div_iff₀ hKpos).mp ((D o).selected_outside_le K hKP)
      unfold rankLoad at h1 h2 ⊢
      rw [← hPart,Finset.sum_union hDis]
      linarith only [h1,h2,hCount]
    have ht := sparseBrackets_mono τ hτ.le μ hμ _ _ hh
    rw [sparseBrackets_add,sparseBrackets_mul,sparseBrackets_mul] at ht
    have hv := sparse_normalized_selector_score τ hτ.ne' x u μ S hMarg K
    exact (hInner'.trans_eq hv.symm).trans ht
  have hSplit (e : E) : ℓ e=outer e+inner e := by
    unfold ℓ outer inner
    rw [sparse_pressure_exact_multiplicity_formula,sparse_pressure_exact_multiplicity_formula]
    let L := @Finset.filter E (fun a => q a<q e)
      (fun a => Classical.propDecidable (q a<q e)) Finset.univ
    let O := @Finset.filter E (fun a => q a<q e ∧ a∉K)
      (fun a => Classical.propDecidable (q a<q e ∧ a∉K)) Finset.univ
    let I := K.filter (fun a => q a<q e)
    change (∑ a∈L,x a*sparseOrdinaryMultiplicity part ordinary e a)=
      (∑ a∈O,x a*sparseOrdinaryMultiplicity part ordinary e a)+
        (∑ a∈I,x a*sparseOrdinaryMultiplicity part ordinary e a)
    have hDis : Disjoint O I := Finset.disjoint_left.mpr (fun a ha hb => by
      simp only [O,I,Finset.mem_filter] at ha hb
      exact ha.2.2 hb.1)
    have hu : O∪I=L := by
      ext a
      simp only [O,I,L,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    rw [← Finset.sum_union hDis,hu]
  have hLow : 3*(k/1000)*(b-R/(k/1000))≤
      F (fun o => rankLoad outer (P o∩K))+F (fun o => rankLoad inner (P o∩K)) := by
    have hPoint (o : Ω) : 3*(k/1000)*(((P o).card:ℝ)-R₀ o/(k/1000))≤ rankLoad ℓ (P o∩K) := by
      have hCard := Finset.card_sdiff_add_card_inter (s := P o) (t := K)
      have hCard' : (((P o\K).card:ℕ):ℝ)+((P o∩K).card:ℝ)=(P o).card := by exact_mod_cast hCard
      have hLe : (((P o).card:ℝ)-R₀ o/(k/1000))≤((P o∩K).card:ℝ) := by
        linarith only [hFew o,hCard']
      have hM := mul_le_mul_of_nonneg_left hLe (show 0≤3*(k/1000) by positivity)
      have hh : 3*(k/1000)*((P o∩K).card:ℝ)≤rankLoad ℓ (P o∩K) := by
        unfold rankLoad
        rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
        exact Finset.sum_le_sum (fun e he => (hKP e).mp (Finset.mem_inter.mp he).2)
      exact hM.trans hh
    have hh := sparseBrackets_mono τ hτ.le μ hμ _ _ hPoint
    have hDiv (a : ℝ) : a/(k/1000)=(k/1000)⁻¹*a := by ring
    simp_rw [hDiv] at hh
    rw [sparseBrackets_mul,sparseBrackets_sub,sparseBrackets_mul,← hDiv _] at hh
    simp_rw [rankLoad,hSplit,Finset.sum_add_distrib] at hh
    rw [sparseBrackets_add] at hh
    exact hh
  have hPressure : 3*(k/1000)*(b-R/(k/1000))≤2*b+1007*R+1500*DD := by
    linarith only [hLow,hOuter,hInside]
  have hCard (o : Ω) : (P o).card+(G o).card=(S o).card := by
    have hh : (G o).card+(P o).card=(S o).card :=
      Finset.card_sdiff_add_card_eq_card (D o).sub
    exact (Nat.add_comm _ _).trans hh
  exact sparse_expected_quantitative_ledger k τ hk hτ x hXpos μ hμ hμ1 S P (fun o => (G o).card)
    hCard hMarg R₀ Δ B' (fun o => (D o).R_nonneg) (fun o => (D o).D_nonneg)
    (fun o => (D o).sample) hCheap hPressure

#print axioms sparse_literal_stability_loss_budget
end
end MatroidBounds
