import Suite.MatroidV22SparseFineSample

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B Ω : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype Ω]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_positive_support_zero_charge
    (τ : ℝ) (hτ : 0<τ) (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o)
    (cost : Ω→ℝ) (hC : ∀ o,0≤cost o)
    (hZ : sparseBrackets τ μ cost≤0) :
    ∀ o,0<μ o → cost o=0 := by
  classical
  intro o ho
  apply le_antisymm _ (hC o)
  apply le_of_not_gt
  intro hn
  have hS : μ o*cost o≤∑ a : Ω,μ a*cost a := by
    simpa using (Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => μ a*cost a)
      (Finset.subset_univ ({o}:Finset Ω)) (fun a _ _ => mul_nonneg (hμ a) (hC a)))
  have hp := (mul_pos ho hn).trans_le hS
  exact (not_lt_of_ge hZ) (mul_pos hτ hp)

/-- Exact equality charges, pointwise on every genuinely selected law
sample, before invoking the projective incidence rigidity theorem. -/
theorem sparse_literal_equality_zero_samples
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (x q : E→ℝ) (hx : ∀ e,0≤x e) (hX : ∀ c T,rankLoad x T≤r c T)
    (hXpos : 0<rankLoad x Finset.univ)
    (k : ℝ) (hk : 10^10≤k) (hK : (Fintype.card C:ℝ)=k)
    (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω,μ o=1) (S : Ω→Finset E)
    (hSelected : ∀ o c,r c (S o)=(S o).card)
    (hMarg : ∀ e,(∑ o∈Finset.univ.filter (fun o => e∈S o),μ o)=x e/(k-1))
    (D : ∀ o,SparseLiteralSample r part ordinary x q k (S o))
    (hCheap0 : ∀ o,0≤(D o).cheap) :
    ∀ o,0<μ o → (D o).P=∅ ∧ (D o).R=0 ∧ (D o).D=0 ∧ (D o).cheap=0 := by
  classical
  let τ := k-1
  have hk0 : 0<k := by linarith
  have hτ : 0<τ := by dsimp [τ]; linarith
  have hτk : τ≤k := by dsimp [τ]; linarith
  let R (o : Ω) := (D o).R
  let DD (o : Ω) := (D o).D
  let C₀ (o : Ω) := (D o).cheap
  let P (o : Ω) := (D o).P
  let f (g : Ω→ℝ) := sparseBrackets τ μ g
  have ⟨hPivot,hCost⟩ := sparse_literal_stability_loss_budget r hr part loc hR h0 ordinary hOrd
    x q hx hX hXpos k τ hk hK hτ hτk (by dsimp [τ]; linarith)
    μ hμ hμ1 S hSelected hMarg D
  have hN (g : Ω→ℝ) (hg : ∀ o,0≤g o) : 0≤f g :=
    mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (hg o)))
  have hCost' : (4/1000)*(f R+f DD)≤0 := by simpa only [τ,sub_self,zero_mul] using hCost
  have hSum : f R+f DD≤0 := nonpos_of_mul_nonpos_right hCost' (by norm_num)
  have hR' : f R≤0 := by linarith only [hSum,hN DD (fun o => (D o).D_nonneg)]
  have hD' : f DD≤0 := by linarith only [hSum,hN R (fun o => (D o).R_nonneg)]
  have hb : f (fun o => ((P o).card:ℝ))≤0 := hPivot.trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hSum)
  let u := sparsePricePressure part ordinary x (fun e a => q e<q a)
  have hCheap := (sparse_hot_pressure_expected_charge k τ hk0 hτ hτk x u
    (sparse_pressure_nonnegative part ordinary x hx _) μ hμ hμ1 S P hMarg R C₀
    (fun o => (D o).hot) (fun o => (D o).exp_sum) (fun o => (D o).cheap_le)).2
  have hc : f C₀≤0 := hCheap.trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hR')
  intro o ho
  have hP := sparse_positive_support_zero_charge τ hτ μ hμ (fun o => ((P o).card:ℝ))
    (fun _ => by positivity) hb o ho
  change ((P o).card:ℝ)=0 at hP
  have he : (P o).card=0 := by exact_mod_cast hP
  refine ⟨Finset.card_eq_zero.mp he,?_,?_,?_⟩
  · exact sparse_positive_support_zero_charge τ hτ μ hμ R (fun o => (D o).R_nonneg) hR' o ho
  · exact sparse_positive_support_zero_charge τ hτ μ hμ DD (fun o => (D o).D_nonneg) hD' o ho
  · exact sparse_positive_support_zero_charge τ hτ μ hμ C₀ hCheap0 hc o ho

#print axioms sparse_literal_equality_zero_samples
end
end MatroidBounds
