import Suite.MatroidV22RainbowAnchorDeficit
import Suite.MatroidClosureBudget
import Suite.MatroidV10SparsePressureAccounting

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C Ω : Type} [Fintype E] [Fintype C] [Fintype Ω]
  [DecidableEq E] [DecidableEq C] [Nonempty C]

theorem sparse_rainbow_max_weight_blocked_somewhere
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r) (S : Finset E)
    (hS : commonRankIndependent r S) (q : E→ℝ) (hq : ∀ e,0<q e)
    (hOpt : ∀ T,commonRankIndependent r T → rankLoad q T≤rankLoad q S) (e : E) :
    0<(sparseBlockedColors r S e).card := by
  classical
  apply Finset.card_pos.mpr
  apply Classical.byContradiction
  intro hn
  have hNone (c : C) : e∉actualRankClosure (r c) S := fun h =>
    hn ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let c : C := Classical.choice inferInstance
  have he : e∉S := fun h => hNone c (subset_actualRankClosure (r c) S h)
  have hInd : commonRankIndependent r (insert e S) := by
    intro c
    have hne : r c (insert e S)≠r c S := fun h =>
      hNone c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hlo := hr.mono c (Finset.subset_insert e S)
    have hhi := hr.step c S e
    rw [Finset.card_insert_of_not_mem he,← hS c]
    omega
  have h := hOpt _ hInd
  unfold rankLoad at h
  rw [Finset.sum_insert he] at h
  linarith only [h,hq e]

/-- The real closure union bound (4), with selected pivots counted once. -/
theorem sparse_rainbow_actual_closure_union_charge
    (r : C→Finset E→ℕ) (P : Finset E) (x : E→ℝ) (hx : ∀ e,0≤x e) :
    let k := (Fintype.card C:ℝ)
    rankLoad x (sparseLiteralClosure r P)≤k*P.card-(k-1)*rankLoad x P-
      sparseRainbowClosureSlack r P x := by
  classical
  dsimp only
  let k := (Fintype.card C:ℝ)
  let Cl (c : C) := actualRankClosure (r c) P
  let U := sparseLiteralClosure r P
  have hP : P⊆U := by
    intro e he
    let c := Classical.choice (inferInstance : Nonempty C)
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,subset_actualRankClosure (r c) P he⟩
  have he : U\P=(Finset.univ : Finset C).biUnion (fun c => Cl c\P) := by
    ext e
    simp only [U,sparseLiteralClosure,Cl,Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun ⟨⟨c,hc⟩,hp⟩ => ⟨c,hc,hp⟩,fun ⟨c,hc,hp⟩ => ⟨⟨c,hc⟩,hp⟩⟩
  have hUnion := sparse_load_biUnion_le (Finset.univ : Finset C) (fun c => Cl c\P) x hx
  rw [← he] at hUnion
  have hS := Finset.sum_sdiff (f := x) hP
  change rankLoad x (U\P)+rankLoad x P=rankLoad x U at hS
  have hCl (c : C) : rankLoad x (Cl c\P)=rankLoad x (Cl c)-rankLoad x P := by
    have hh := Finset.sum_sdiff (f := x) (subset_actualRankClosure (r c) P)
    change rankLoad x (Cl c\P)+rankLoad x P=rankLoad x (Cl c) at hh
    linarith only [hh]
  simp_rw [hCl] at hUnion
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hUnion
  have hEq : sparseRainbowClosureSlack r P x=k*(P.card:ℝ)-(∑ c : C,rankLoad x (Cl c)) := by
    unfold sparseRainbowClosureSlack k Cl
    simp [Finset.sum_sub_distrib,nsmul_eq_mul]
  change rankLoad x U≤k*(P.card:ℝ)-(k-1)*rankLoad x P-sparseRainbowClosureSlack r P x
  rw [hEq]
  nlinarith only [hUnion,hS]

/-- The original normalized closure, variance and squared-mass bounds
for the checked positive-extreme critical law. -/
theorem sparse_rainbow_actual_variance_budget
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (x q : E→ℝ) (hx : x∈commonRankSet r) (hq : ∀ e,0<q e)
    (S : Ω→Finset E) (hS : ∀ o,commonRankIndependent r (S o))
    (hOpt : ∀ o T,commonRankIndependent r T → rankLoad q T≤rankLoad q (S o))
    (τ : ℝ) (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω,μ o=1)
    (hMarg : ∀ e,(∑ o∈Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ)
    (hk : (2:ℝ)≤Fintype.card C)
    (hD : 0≤(Fintype.card C:ℝ)*rankLoad x Finset.univ-Fintype.card E)
    (hτ : (Fintype.card C:ℝ)-1≤τ) :
    let k := (Fintype.card C:ℝ)
    let X := rankLoad x Finset.univ
    let V := ∑ e : E,(k*x e-1)^2
    sparseBrackets τ μ (fun o => sparseRainbowClosureSlack r (S o) x+
      sparseRainbowExtraBlockMass r (S o) x)≤X/k ∧
    V≤2*X ∧ (∑ e : E,x e^2)≤X/(k-1) := by
  classical
  dsimp only
  let k := (Fintype.card C:ℝ)
  let X := rankLoad x Finset.univ
  let V := ∑ e : E,(k*x e-1)^2
  let D := k*X-Fintype.card E
  let Cl (o : Ω) (c : C) := actualRankClosure (r c) (S o)
  let s (o : Ω) := sparseRainbowClosureSlack r (S o) x
  let m (o : Ω) := sparseRainbowExtraBlockMass r (S o) x
  let T := sparseBrackets τ μ (fun o => s o+m o)
  have hk0 : 0<k := by dsimp [k]; linarith
  have hd : 0<k-1 := by dsimp [k]; linarith
  have ht : 0<τ := by linarith
  have hCount (o : Ω) (e : E) : 1≤(sparseBlockedColors r (S o) e).card :=
    sparse_rainbow_max_weight_blocked_somewhere r hr (S o) (hS o) q hq (hOpt o) e
  have hs (o : Ω) : 0≤s o := by
    apply Finset.sum_nonneg
    intro c _
    have h := hx.2 c (Cl o c)
    rw [actualRankClosure_rank (r c) (hr.mono c) (hr.submod c),hS o c] at h
    exact sub_nonneg.mpr h
  have hm (o : Ω) : 0≤m o := Finset.sum_nonneg (fun a _ => mul_nonneg (by positivity) (hx.1 a))
  have hT : 0≤T := mul_nonneg ht.le (Finset.sum_nonneg (fun o _ =>
    mul_nonneg (hμ o) (add_nonneg (hs o) (hm o))))
  have hV : 0≤V := Finset.sum_nonneg (fun e _ => sq_nonneg _)
  have hX : 0≤X := Finset.sum_nonneg (fun e _ => hx.1 e)
  have hBudget := closure_budget x μ S Cl τ ht.ne' hk0.ne' hμ1 hMarg
    (fun o e he c => subset_actualRankClosure (r c) (S o) he)
  have hsE (o : Ω) : closureSlack x S Cl o = s o := by
    unfold closureSlack s sparseRainbowClosureSlack
    simp only [Cl,rankLoad,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have hmE (o : Ω) : duplicateMass x S Cl o = m o := by
    unfold duplicateMass m sparseRainbowExtraBlockMass
    rw [Finset.sdiff_eq_filter]
    apply Finset.sum_congr rfl
    intro e _
    have he := Nat.cast_sub (R := ℝ) (hCount o e)
    change (↑(sparseBlockedColors r (S o) e).card-1)*x e=
      (↑((sparseBlockedColors r (S o) e).card-1))*x e
    rw [he,Nat.cast_one]
  simp_rw [hsE,hmE] at hBudget
  change (k-1+1/k-τ)*X=(k-1)/k^2*(D+V)+T at hBudget
  have hRest : (k-1)/k^2*(D+V)+T≤X/k := by
    rw [← hBudget]
    calc
      _ ≤ (1/k)*X := mul_le_mul_of_nonneg_right (by change k-1≤τ at hτ; linarith only [hτ]) hX
      _ = _ := by rw [mul_comm,mul_one_div]
  have hD0 : 0≤D := hD
  have hDV : 0≤(k-1)/k^2*(D+V) := mul_nonneg (div_nonneg hd.le (sq_nonneg k)) (add_nonneg hD0 hV)
  have hT' : T≤X/k := by linarith only [hDV,hRest]
  have hV' : V≤2*X := by
    have h0 : (k-1)/k^2*V≤X/k := by
      have h := mul_nonneg (div_nonneg hd.le (sq_nonneg k)) hD0
      linarith only [h,hT,hRest,mul_add ((k-1)/k^2) D V]
    have h1 : (k-1)*V≤X*k := by
      have hh := mul_le_mul_of_nonneg_right h0 (sq_nonneg k)
      convert hh using 1 <;> field_simp [hk0.ne'] <;> ring
    apply le_of_mul_le_mul_left _ hd
    calc
      _ ≤ X*k := h1
      _ ≤ _ := by
        have hh : k≤2*(k-1) := by dsimp [k]; linarith
        nlinarith only [mul_le_mul_of_nonneg_right hh hX]
  have hVar : D+V=k^2*(∑ e : E,x e^2)-k*X := by
    have he (e : E) : (k*x e-1)^2=k^2*(x e^2)-2*k*x e+1 := by ring
    unfold D V X rankLoad
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,mul_one,← Finset.mul_sum]
    ring
  have hSq : (∑ e : E,x e^2)≤X/(k-1) := by
    apply (le_div_iff₀ hd).mpr
    rw [hVar] at hBudget
    have hEq : (k-1)/k^2*(k^2*(∑ e : E,x e^2)-k*X)=
        (k-1)*(∑ e : E,x e^2)-(k-1)*(X/k) := by field_simp [hk0.ne']; ring
    rw [hEq] at hBudget
    have hSum : (∑ e : E,x e^2)*(k-1)=(k-1)*(∑ e : E,x e^2) := mul_comm _ _
    have hRat : (k-1)*(X/k)=X-X/k := by field_simp [hk0.ne']; ring
    rw [hSum]
    rw [hRat] at hBudget
    have hh : 0≤(τ-(k-1))*X := mul_nonneg (sub_nonneg.mpr hτ) hX
    have hF : (k-1+1/k-τ)*X=(k-1-τ)*X+X/k := by field_simp [hk0.ne'] <;> ring
    rw [hF] at hBudget
    nlinarith only [hBudget,hT,hh]
  exact ⟨hT',hV',hSq⟩

#print axioms sparse_rainbow_max_weight_blocked_somewhere
#print axioms sparse_rainbow_actual_closure_union_charge
#print axioms sparse_rainbow_actual_variance_budget
end
end MatroidBounds
