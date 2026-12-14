import Suite.MatroidV22SparseExactEndpoint
import Suite.MatroidV22SparseStabilitySample
import Suite.MatroidV22SparseMarkovSelection

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B Ω : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype Ω]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Choose one actual minimum admissible realization satisfying all
three quantitative source controls. -/
theorem sparse_stability_choose_actual_sample
    (M : SparseExactModel E C B) (d : ℕ) (hd : 10^10≤d+1)
    (hK : Fintype.card C=d+1) (x q : E→ℝ) (hx : x∈commonRankSet M.r)
    (hxP : ∀ e,0<x e) (hq : ∀ e,0<q e) (hX : 0<rankLoad x Finset.univ)
    (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω,μ o=1)
    (S : Ω→Finset E) (hS : ∀ o,commonRankIndependent M.r (S o))
    (hOpt : ∀ o T,commonRankIndependent M.r T → rankLoad q T≤rankLoad q (S o))
    (δ : ℝ) (hδ : 0≤δ ∧ δ≤1)
    (hMarg : ∀ e,(∑ o∈Finset.univ.filter (fun o => e∈S o),μ o)=x e/((d:ℝ)-δ)) :
    let k := (d:ℝ)+1
    let ord := sparseActualOrdinary M.part M.loc
    let X := rankLoad x Finset.univ
    ∃ (o : Ω) (D : SparseLiteralSample M.r M.part ord x q k (S o)) (z : E→ℝ) (Q B' : E→Finset E),
      let G := S o\D.P
      let U := sparseLiteralClosure M.r D.P
      (D.P.card:ℝ)≤2*10^9*δ*X/k^2 ∧ D.D≤1500*δ*X/k ∧ D.cheap≤6000*δ*X/k ∧
      SparseLiteralResidual M.r M.part M.loc x D.P z ∧
      (Finset.univ\U)=G.biUnion (fun g => Q g∪B' g) ∧
      Set.PairwiseDisjoint (↑G : Set E) (fun g => Q g∪B' g) ∧
      (∀ g∈G,Disjoint (Q g) (B' g)) ∧
      (∀ g∈G,∀ e∈Q g,q e=q g ∧ ∀ c,finiteContractRank (M.r c) D.P {e}=1) ∧
      (∀ g∈G,∀ e∈Q g,∀ a∈Q g,∃ c,finiteContractRank (M.r c) D.P {e,a}≤1) ∧
      (∀ g∈G,rankLoad z (Q g)≤d) ∧
      D.D=(∑ g∈G,((d:ℝ)-rankLoad z (Q g))) ∧
      D.cheap=(∑ g∈G,rankLoad x (B' g)) ∧
      (∀ g∈G,rankLoad x (Q g)≤2*k) ∧
      rankLoad (fun e => x e-z e) Finset.univ≤k*(D.P.card:ℝ) := by
  classical
  dsimp only
  let k : ℝ := (d:ℝ)+1
  let τ : ℝ := (d:ℝ)-δ
  let ord := sparseActualOrdinary M.part M.loc
  let X := rankLoad x Finset.univ
  have hk : (10^10:ℝ)≤k := by dsimp [k]; exact_mod_cast hd
  have hk0 : 0<k := by linarith
  have hK' : (Fintype.card C:ℝ)=k := by dsimp [k]; exact_mod_cast hK
  have hτk : τ≤k := by dsimp [τ,k]; linarith only [hδ.1]
  have hτLow : k/2≤τ := by
    have hh : (4:ℝ)≤k := (by norm_num : (4:ℝ)≤10^10).trans hk
    change (d:ℝ)+1 ≥ 4 at hh
    dsimp [τ,k]
    linarith only [hh,hδ.2]
  have hτ0 : 0<τ := (by positivity : 0<k/2).trans_le hτLow
  have hOrd (c : C) (b : B) (ho : ord (c,b)) (T : Finset E) (hT : ∀ e∈T,M.part c e=b) :
      M.loc (c,b) T≤1 := (M.mono (c,b) (show T⊆Finset.univ.filter (fun a => M.part c a=b) from
        fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT e he⟩)).trans ho
  have hBox (e : E) : 0≤x e ∧ x e≤1 := by
    refine ⟨hx.1 e,?_⟩
    let c := Classical.choice (inferInstance : Nonempty C)
    have hh := hx.2 c {e}
    rw [M.hr.singleton] at hh
    simpa [rankLoad] using hh
  have hExc (a : E) := M.sparse a
  simp_rw [hK'] at hExc
  have hFine (o : Ω) := sparse_literal_stability_sample_construct M.r M.hr M.part M.loc
    M.sum M.zero M.mono M.submod M.card d hd hK x hBox hx.2 q hq (S o) (hS o) (hOpt o) hExc
  let data (o : Ω) := (hFine o).choose
  let b (o : Ω) := ((data o).P.card:ℝ)
  let RS (o : Ω) := (data o).R
  let D (o : Ω) := (data o).D
  let Bm (o : Ω) := (data o).cheap
  let f (g : Ω→ℝ) := sparseBrackets τ μ g
  let Y := δ*X
  have hY : 0≤Y := mul_nonneg hδ.1 hX.le
  have hC₀ (o : Ω) : 0≤Bm o := by
    obtain ⟨z,Q,B',hz,hPart,hDis,hQB,hQ,hMeet,hUp,hD,hCheap,hMassCap,hLoss⟩ := (hFine o).choose_spec
    change 0≤((hFine o).choose).cheap
    rw [hCheap]
    exact Finset.sum_nonneg (fun g _ => Finset.sum_nonneg (fun e _ => hx.1 e))
  have ⟨hB,hBudget⟩ := sparse_literal_stability_loss_budget M.r M.hr M.part M.loc
    M.sum M.zero ord hOrd x q hx.1 hx.2 hX k τ hk hK' hτ0 hτk
    (by dsimp [k,τ]; linarith only [hδ.2]) μ hμ hμ1 S hS hMarg data
  have hFull : f RS+f D≤250*Y := by
    change (4/1000)*(f RS+f D)≤(k-1-τ)*X at hBudget
    have hEq : k-1-τ=δ := by dsimp [k,τ]; ring
    rw [hEq] at hBudget
    change (4/1000)*(f RS+f D)≤Y at hBudget
    linarith only [hBudget]
  have hfR : 0≤f RS := mul_nonneg hτ0.le (Finset.sum_nonneg (fun o _ =>
    mul_nonneg (hμ o) (data o).R_nonneg))
  have hfD : 0≤f D := mul_nonneg hτ0.le (Finset.sum_nonneg (fun o _ =>
    mul_nonneg (hμ o) (data o).D_nonneg))
  let u := sparsePricePressure M.part ord x (fun f a => q f<q a)
  have hCheap := (sparse_hot_pressure_expected_charge k τ hk0 hτ0 hτk x u
    (sparse_pressure_nonnegative M.part ord x hx.1 _) μ hμ hμ1 S (fun o => (data o).P) hMarg RS Bm
    (fun o => (data o).hot) (fun o => (data o).exp_sum) (fun o => (data o).cheap_le)).2
  have hNorm (g : Ω→ℝ) (hg : ∀ o,0≤g o) (b : ℝ) (hB : f g≤b) :
      (∑ o : Ω,μ o*g o)≤2*b/k := by
    apply (le_div_iff₀ hk0).mpr
    have hP := mul_le_mul_of_nonneg_right hτLow
      (Finset.sum_nonneg (s := (Finset.univ : Finset Ω)) (fun o _ => mul_nonneg (hμ o) (hg o)))
    change τ*(∑ o : Ω,μ o*g o)≤b at hB
    calc
      _ = 2 * (k / 2 * ∑ o : Ω, μ o*g o) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hP.trans hB) (by norm_num)
  have hpB : f b≤(10^6/k)*(250*Y) := hB.trans (mul_le_mul_of_nonneg_left hFull (by positivity))
  have hDB : f D≤250*Y := by linarith only [hFull,hfR]
  have hCB : f Bm≤1000*Y := by
    change f Bm≤4*f RS at hCheap
    linarith only [hCheap,hFull,hfD]
  let cost : Fin 3→Ω→ℝ := ![b,D,Bm]
  let budget : Fin 3→ℝ := ![5*10^8*Y/k^2,500*Y/k,2000*Y/k]
  have hCn (i : Fin 3) (o : Ω) : 0≤cost i o := by
    fin_cases i
    · change 0≤b o; unfold b; positivity
    · exact (data o).D_nonneg
    · exact hC₀ o
  have hBn (i : Fin 3) : 0≤budget i := by
    fin_cases i
    · change 0≤5*10^8*Y/k^2; positivity
    · change 0≤500*Y/k; positivity
    · change 0≤2000*Y/k; positivity
  have hEx (i : Fin 3) : (∑ o : Ω,μ o*cost i o)≤budget i := by
    fin_cases i
    · change (∑ o : Ω,μ o*b o)≤5*10^8*Y/k^2
      apply (hNorm b (fun o => hCn 0 o) _ hpB).trans_eq
      field_simp [hk0.ne']
      ring
    · change (∑ o : Ω,μ o*D o)≤500*Y/k
      exact (hNorm D (fun o => hCn 1 o) _ hDB).trans_eq (by ring)
    · change (∑ o : Ω,μ o*Bm o)≤2000*Y/k
      exact (hNorm Bm (fun o => hCn 2 o) _ hCB).trans_eq (by ring)
  obtain ⟨o,hO,hSelect⟩ := sparse_stability_simultaneous_expected_selection μ hμ hμ1 cost hCn budget hBn hEx
  obtain ⟨z,Q,B',hz,hPart,hDis,hQB,hQ,hMeet,hUp,hD,hBmb,hMassCap,hLoss⟩ := (hFine o).choose_spec
  have hPbound : b o≤2*10^9*Y/k^2 := by
    have hh := hSelect 0
    change b o≤(Fintype.card (Fin 3):ℝ)*(5*10^8*Y/k^2) at hh
    simp only [Fintype.card_fin,Nat.cast_ofNat] at hh
    exact hh.trans (by
      have h := div_nonneg (show 0≤Y from hY) (show 0≤k^2 from sq_nonneg k)
      calc
        _ = (3*5*10^8:ℝ)*(Y/k^2) := by ring
        _ ≤ (2*10^9:ℝ)*(Y/k^2) := mul_le_mul_of_nonneg_right (by norm_num) h
        _ = _ := by ring)
  have hDbound : D o≤1500*Y/k := by
    have hh := hSelect 1
    change D o≤(Fintype.card (Fin 3):ℝ)*(500*Y/k) at hh
    simp only [Fintype.card_fin,Nat.cast_ofNat] at hh
    exact hh.trans_eq (by ring)
  have hBbound : Bm o≤6000*Y/k := by
    have hh := hSelect 2
    change Bm o≤(Fintype.card (Fin 3):ℝ)*(2000*Y/k) at hh
    simp only [Fintype.card_fin,Nat.cast_ofNat] at hh
    exact hh.trans_eq (by ring)
  have hEq : Y=δ*(rankLoad x Finset.univ) := rfl
  refine ⟨o,data o,z,Q,B',?_,?_,?_,hz,hPart,hDis,hQB,hQ,hMeet,hUp,hD,hBmb,hMassCap,hLoss⟩
  · simpa only [mul_assoc,hEq] using hPbound
  · simpa only [mul_assoc,hEq] using hDbound
  · simpa only [mul_assoc,hEq] using hBbound

#print axioms sparse_stability_choose_actual_sample
end
end MatroidBounds
