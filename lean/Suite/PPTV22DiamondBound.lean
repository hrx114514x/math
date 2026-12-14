import Suite.PPTV22NuclearNorm
import Suite.PPTV22PaddedCertificate

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B R I : Type} [Fintype A] [Fintype B] [Fintype R] [Fintype I]
variable [DecidableEq A] [DecidableEq B] [DecidableEq R]
local notation "M" => Matrix (R×A) (R×A) ℂ

def amplifyDecompositionViaKraus (K : I→Matrix B A ℂ) {X : M}
    (D : OuterDecomposition X) :
    OuterDecomposition (∑ i, ((1:Matrix R R ℂ) ⊗ₖ K i)*X*((1:Matrix R R ℂ) ⊗ₖ K i)ᴴ) where
  I := D.I × I
  u p := (((1:Matrix R R ℂ) ⊗ₖ K p.2) *ᵥ D.u p.1)
  v p := (((1:Matrix R R ℂ) ⊗ₖ K p.2) *ᵥ D.v p.1)
  eq := by
    let L (i : I) := (1:Matrix R R ℂ) ⊗ₖ K i
    have e : (∑ i,L i*X*(L i)ᴴ)=(∑ i,L i*(∑ j,pairOuter (D.u j) (D.v j))*(L i)ᴴ) := by
      exact congrArg (fun Z : M => ∑ i,L i*Z*(L i)ᴴ) D.eq.symm
    rw [Fintype.sum_prod_type,e]
    simp_rw [Matrix.mul_sum,Matrix.sum_mul,outer_congruence_rect]
    exact Finset.sum_comm

theorem amplifyDecompositionViaKraus_cost (K : I→Matrix B A ℂ) {X : M}
    (D : OuterDecomposition X)
    (ht : ∀ X : Matrix A A ℂ, (∑ i,K i*X*(K i)ᴴ).trace=X.trace) :
    (amplifyDecompositionViaKraus K D).cost≤D.cost := by
  simp only [OuterDecomposition.cost,amplifyDecompositionViaKraus,Fintype.sum_prod_type]
  exact Finset.sum_le_sum (fun j _ => amp_kraus_outer_cost K ht (D.u j) (D.v j))

theorem channel_kraus_actual (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) (h : (PPTChoi.choi G).PosSemidef) :
    ∃ K : A×B→Matrix B A ℂ, ∀ X, G X=∑ i,K i*X*(K i)ᴴ := by
  have e : mapFromChoi (PPTChoi.choi G)=G := by
    apply choi_injective_actual
    exact choi_mapFromChoi _
  simpa only [e] using mapFromChoi_kraus (PPTChoi.choi G) h

def OuterDecomposition.retarget {K : Type} [Fintype K] {X Y : Matrix K K ℂ}
    (D : OuterDecomposition X) (e : X=Y) : OuterDecomposition Y where
  I := D.I
  u := D.u
  v := D.v
  eq := D.eq.trans e

def channelAmplifiedDecomposition (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    {X : M} (D : OuterDecomposition X) (h : (PPTChoi.choi G).PosSemidef) :
    OuterDecomposition (amplifyChannel G X) :=
  let K := (channel_kraus_actual G h).choose
  let hk := (channel_kraus_actual G h).choose_spec
  (amplifyDecompositionViaKraus K D).retarget (amplify_actual_kraus G K hk X).symm

theorem channelAmplifiedDecomposition_cost (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    {X : M} (D : OuterDecomposition X) (h : (PPTChoi.choi G).PosSemidef)
    (ht : ∀ X, (G X).trace=X.trace) :
    (channelAmplifiedDecomposition G D h).cost≤D.cost := by
  change (amplifyDecompositionViaKraus (channel_kraus_actual G h).choose D).cost≤D.cost
  exact amplifyDecompositionViaKraus_cost _ _ (fun X => by
    rw [← (channel_kraus_actual G h).choose_spec X,ht])

theorem amplify_sub_real_scale (G F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) (t : ℝ) (X : M) :
    amplifyChannel ((t:ℂ)•(G-F)) X =
      (t:ℂ)•amplifyChannel G X+((-t:ℝ):ℂ)•amplifyChannel F X := by
  ext p q
  simp [amplifyChannel,sub_mul,mul_sub,sub_eq_add_neg]

/-- Diamond bound quantified over every finite reference system and
every (not necessarily Hermitian) input, via the projective trace norm. -/
def ProjectiveDiamondLE (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) (δ : ℝ) : Prop :=
  ∀ (R : Type) (f : Fintype R) (d : DecidableEq R) (X : Matrix (R×A) (R×A) ℂ),
    letI := f
    letI := d
    nuclearSize (amplifyChannel G X) ≤ δ*nuclearSize X

theorem channel_difference_projectiveDiamond (G F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (pg : (PPTChoi.choi G).PosSemidef) (pf : (PPTChoi.choi F).PosSemidef)
    (tg : ∀ X, (G X).trace=X.trace) (tf : ∀ X, (F X).trace=X.trace) (t : ℝ) (t0 : 0<t) :
    ProjectiveDiamondLE ((t:ℂ)•(G-F)) (2*t) := by
  intro R f d X
  letI := f
  letI := d
  have p : 0<2*t := by positivity
  rw [mul_comm (2*t)]
  apply (div_le_iff₀ p).mp
  apply le_nuclearSize
  intro D
  apply (div_le_iff₀ p).mpr
  let dg := channelAmplifiedDecomposition G D pg
  let df := channelAmplifiedDecomposition F D pf
  let DD := (dg.scale t).plus (df.scale (-t))
  have e := nuclearSize_le_cost DD
  have e' : nuclearSize (amplifyChannel ((t:ℂ)•(G-F)) X) ≤ DD.cost := by
    rw [amplify_sub_real_scale G F t X]
    exact e
  have z : DD.cost ≤ D.cost*(2*t) := by
    dsimp [DD]
    rw [OuterDecomposition.plus_cost,OuterDecomposition.scale_cost,OuterDecomposition.scale_cost,
      abs_of_nonneg t0.le, abs_neg, abs_of_nonneg t0.le]
    have g := mul_le_mul_of_nonneg_left (channelAmplifiedDecomposition_cost G D pg tg) t0.le
    have f := mul_le_mul_of_nonneg_left (channelAmplifiedDecomposition_cost F D pf tf) t0.le
    nlinarith
  exact e'.trans z

#print axioms channel_difference_projectiveDiamond
end
end LeanSuite.PPTSlot
