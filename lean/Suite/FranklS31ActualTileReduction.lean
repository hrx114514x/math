import Suite.FranklS31ActualFeatureSeries

namespace FranklS31ActualTileReduction
open scoped Topology BigOperators
open Filter Set Finset
open FranklS31ActualNorm FranklS31ActualFeatureSeries FranklS31FeatureGram
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22ShiftTwoPointMin (convex_meanSimplex)
open FranklV22ShiftMomentConcavity
open FranklV22YZEarlyTangent (A0)

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def feature (x p : J→ℝ) : ℝ := ∑ i,p i*rateFeature (x i)
noncomputable def featureCut (x p : J→ℝ) (n : ℕ) : ℝ := ∑ j∈range n,d (j+2)*moment x p (j+1)
noncomputable def penaltyPair (x p : J→ℝ) : ℝ := ∑ i,∑ j,p i*p j*pen (x i*x j)
noncomputable def penaltyCut (x p : J→ℝ) (n : ℕ) : ℝ :=
  ∑ j∈range n,c (j+2)*(moment x p (j+1))^2

theorem featureCut_limit (x p : J→ℝ) (hx : ∀ i,x i∈Set.Ioc (0:ℝ) 1) :
    Tendsto (featureCut x p) atTop (𝓝 (feature x p)) := by
  unfold feature
  have H := tendsto_finset_sum (univ : Finset J)
    (fun i _ => (actual_feature_series (hx i)).const_mul (p i))
  convert H using 1
  ext n
  unfold featureCut moment
  simp only [mul_sum]
  rw [sum_comm (s:=range n) (t:=(univ : Finset J))]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem penaltyCut_limit (x p : J→ℝ) (hx : ∀ i,x i∈Set.Ioc (0:ℝ) 1) :
    Tendsto (penaltyCut x p) atTop (𝓝 (penaltyPair x p)) := by
  unfold penaltyPair
  have hxy (i j : J) : x i*x j∈Set.Ioc (0:ℝ) 1 :=
    ⟨mul_pos (hx i).1 (hx j).1,
      (mul_le_of_le_one_right (hx i).1.le (hx j).2).trans (hx i).2⟩
  have H := tendsto_finset_sum (univ : Finset J) (fun i _ =>
    tendsto_finset_sum (univ : Finset J) (fun j _ =>
      (actual_penalty_series (hxy i j)).const_mul (p i*p j)))
  convert H using 1
  ext n
  unfold penaltyCut
  simp only [mul_sum]
  simp_rw [sum_comm (s := (univ : Finset J)) (t := range n)]
  apply sum_congr rfl
  intro j _
  unfold moment
  rw [pow_two,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_pow]
  ring

noncomputable def flow (x L p : J→ℝ) (fc ξ fl fh : ℝ) :=
  linearWeighted L p-penaltyPair x p+reciprocalPoly s31HighN ξ (feature x p-fc)-
    max (reciprocalPoly s31HighN ξ (fl-fc)) (reciprocalPoly s31HighN ξ (fh-fc))

noncomputable def cutFlow (x L p : J→ℝ) (fc ξ fl fh : ℝ) (n : ℕ) :=
  linearWeighted L p-penaltyCut x p n+reciprocalPoly s31HighN ξ (featureCut x p n-fc)-
    max (reciprocalPoly s31HighN ξ (fl-fc)) (reciprocalPoly s31HighN ξ (fh-fc))

theorem cutFlow_limit (x L p : J→ℝ) (fc ξ fl fh : ℝ) (hx : ∀ i,x i∈Set.Ioc (0:ℝ) 1) :
    Tendsto (cutFlow x L p fc ξ fl fh) atTop (𝓝 (flow x L p fc ξ fl fh)) := by
  have Hc : Continuous (reciprocalPoly s31HighN ξ) := by
    unfold reciprocalPoly
    fun_prop
  exact ((tendsto_const_nhds.sub (penaltyCut_limit x p hx)).add
      (Hc.continuousAt.tendsto.comp ((featureCut_limit x p hx).sub tendsto_const_nhds))).sub
    tendsto_const_nhds

theorem cutFlow_concave (x L : J→ℝ) (e fc ξ fl fh : ℝ) (n : ℕ) :
    ConcaveOn ℝ (meanSimplex (fun i=>A0 (x i)) e) (fun p=>cutFlow x L p fc ξ fl fh n) := by
  have k (i : ℕ) : 0<c (i+2) := c_pos (by omega) scale_lower
  let u (i : ℕ) := d (i+2)/c (i+2)
  have prod (i : ℕ) : c (i+2)*u i = d (i+2) := by
    dsimp only [u]
    field_simp [(k i).ne'] <;> ring
  have dev (i : ℕ) : c (i+2)*(u i)^2 = (d (i+2))^2/c (i+2) := by
    dsimp only [u]
    field_simp [(k i).ne'] <;> ring
  have HN : (∑ i∈range n,c (i+2)*(u i)^2) ≤ s31HighN := by
    simp only [dev]
    exact actual_s31_uniform_norm n
  have H := moment_gram_reciprocal_concave (range n) (fun i=>c (i+2)) u
    (fun i j=>x j^(i+1)) (fun i=>A0 (x i)) L e s31HighN (-ξ) fc
    (max (reciprocalPoly s31HighN ξ (fl-fc)) (reciprocalPoly s31HighN ξ (fh-fc)))
    (fun i _=>(k i).le) (by norm_num [s31HighN]) HN
  convert H using 1
  ext p
  simp only [cutFlow,penaltyCut,featureCut,moment,linearWeighted,prod,reciprocalPoly]
  ring

theorem flow_concave (x L : J→ℝ) (e fc ξ fl fh : ℝ) (hx : ∀ i,x i∈Set.Ioc (0:ℝ) 1) :
    ConcaveOn ℝ (meanSimplex (fun i=>A0 (x i)) e) (fun p=>flow x L p fc ξ fl fh) := by
  refine ⟨convex_meanSimplex _ _,?_⟩
  intro p hp q hq a b ha hb hab
  have hp' := cutFlow_limit x L p fc ξ fl fh hx
  have hq' := cutFlow_limit x L q fc ξ fl fh hx
  have hr' := cutFlow_limit x L (blend a b p q) fc ξ fl fh hx
  change a*flow x L p fc ξ fl fh+b*flow x L q fc ξ fl fh ≤ flow x L (blend a b p q) fc ξ fl fh
  exact le_of_tendsto_of_tendsto ((hp'.const_mul a).add (hq'.const_mul b)) hr'
    (Eventually.of_forall fun n=>(cutFlow_concave x L e fc ξ fl fh n).2 hp hq ha hb hab)

/-- Exact entropy coordinate, actual rates and original labels. The
minimizer need not satisfy the input feature tile or reciprocal cap. -/
theorem actual_s31_two_original_labels (x L p : J→ℝ) (q fc ξ fl fh : ℝ)
    (hx : ∀ i,x i∈Set.Ioc (0:ℝ) 1) (hp : p∈meanSimplex (fun i=>A0 (x i)) (A0 q)) :
    ∃ r∈meanSimplex (fun i=>A0 (x i)) (A0 q), ((univ.filter (fun i=>0<r i)).card≤2) ∧
      flow x L r fc ξ fl fh≤flow x L p fc ξ fl fh := by
  refine exists_two_original_labels _ _ p _ hp ?_ (flow_concave x L (A0 q) fc ξ fl fh hx)
  unfold flow linearWeighted penaltyPair reciprocalPoly feature
  fun_prop

/-- The S31 pair Gram is the exact coefficient kernel, not a free
negative-semidefinite hypothesis. -/
noncomputable def gram (x y : ℝ) := pen (x*x)+pen (y*y)-2*pen (x*y)

theorem pair_gram_cancels_site (x p : J→ℝ) (hp : ∑ i,p i=1) :
    (∑ i,p i*(-pen (x i*x i)))+
      (1/2:ℝ)*(∑ i,∑ j,p i*p j*gram (x i) (x j)) = -penaltyPair x p := by
  let D := fun i=>pen (x i*x i)
  have hd₁ : (∑ i,∑ j,p i*p j*D i) = ∑ i,p i*D i := by
    apply sum_congr rfl
    intro i _
    have val : (∑ j,p i*p j*D i) = p i*D i*(∑ j,p j) := by
      rw [mul_sum]
      exact sum_congr rfl (fun j _=>by ring)
    rw [val,hp,mul_one]
  have hd₂ : (∑ i,∑ j,p i*p j*D j) = ∑ i,p i*D i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have val : (∑ j,p j*p i*D i) = p i*D i*(∑ j,p j) := by
      rw [mul_sum]
      exact sum_congr rfl (fun j _=>by ring)
    rw [val,hp,mul_one]
  have he : (∑ i,∑ j,p i*p j*gram (x i) (x j)) =
      2*(∑ i,p i*D i)-2*penaltyPair x p := by
    unfold gram penaltyPair
    change (∑ i,∑ j,p i*p j*(D i+D j-2*pen (x i*x j)))=_
    simp_rw [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    rw [hd₁,hd₂]
    simp only [mul_sum]
    ring_nf
    simp_rw [←sum_mul]
    ring
  rw [he]
  simp only [mul_neg,sum_neg_distrib]
  change -(∑ i,p i*D i)+_ = _
  ring

/-- Source site weights including the actual affine reciprocal term. -/
noncomputable def siteAffine (x common : J→ℝ) (energy η m : ℝ) (i : J) :=
    -2*FranklV22YZEarlyRawTransfer.histPrice*V (x i)+energy*common i+η*m/x i

/-- The reciprocal correction is nonpositive on a physical input law;
the minimizer on the entropy simplex is not required to obey this cap. -/
theorem reciprocal_physical_nonpos (x p : J→ℝ) (η m : ℝ) (hη : 0≤η)
    (hphysical : m*(∑ i,p i/x i)≤1) :
    η*(m*(∑ i,p i/x i)-1)≤0 :=
  mul_nonpos_of_nonneg_of_nonpos hη (sub_nonpos.mpr hphysical)

theorem actual_feature_tile_nonpos {ψ fc fl fh ξ : ℝ}
    (hl : fl≤ψ) (hh : ψ≤fh) :
    reciprocalPoly s31HighN ξ (ψ-fc) -
    max (reciprocalPoly s31HighN ξ (fl-fc)) (reciprocalPoly s31HighN ξ (fh-fc)) ≤ 0 := by
  have H := feature_tile_reciprocal_correction_nonpos (N:=s31HighN) (ψ:=fc) (fc:=ψ) (ξ:=-ξ)
    (by norm_num [s31HighN]) hl hh
  have mirror (z : ℝ) :
      reciprocalPoly s31HighN (-ξ) (fc-z)=reciprocalPoly s31HighN ξ (z-fc) := by
    unfold reciprocalPoly
    ring
  simpa only [mirror] using H

/-- Exact S31 corrected functional with its original pair Gram, affine
site and −η offset. The output retains only original feature labels,
not new values with the same mean. The physical caps apply to the
starting law only, before minimization. -/
theorem actual_s31_pair_form_reduces_to_two_labels
    (x common p : J→ℝ) (q fc ξ fl fh energy η m fixed : ℝ)
    (hx : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (hp : p∈meanSimplex (fun i=>A0 (x i)) (A0 q))
    (hl : fl≤feature x p) (hh : feature x p≤fh)
    (hη : 0≤η) (hphysical : m*(∑ i,p i/x i)≤1) :
    let L := siteAffine x common energy η m
    let C := fun r => fixed-η+(∑ i,r i*(L i-pen (x i*x i)))+
      (1/2:ℝ)*(∑ i,∑ j,r i*r j*gram (x i) (x j))+
      reciprocalPoly s31HighN ξ (feature x r-fc)-
      max (reciprocalPoly s31HighN ξ (fl-fc)) (reciprocalPoly s31HighN ξ (fh-fc))
    ∃ r∈meanSimplex (fun i=>A0 (x i)) (A0 q), ((univ.filter (fun i=>0<r i)).card≤2) ∧
      C r≤fixed+linearWeighted (siteAffine x common energy 0 m) p-penaltyPair x p := by
  dsimp only
  let L := siteAffine x common energy η m
  obtain ⟨r,hr,hsupp,hmin⟩ := actual_s31_two_original_labels x L p q fc ξ fl fh hx hp
  refine ⟨r,hr,hsupp,?_⟩
  have hpair := pair_gram_cancels_site x r hr.2.1
  have hw (a : J→ℝ) :
      (∑ i,a i*(L i-pen (x i*x i)))=linearWeighted L a+(∑ i,a i*(-pen (x i*x i))) := by
    unfold linearWeighted
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _=>by ring
  have hL : linearWeighted L p =
      linearWeighted (siteAffine x common energy 0 m) p+η*m*(∑ i,p i/x i) := by
    unfold linearWeighted L siteAffine
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun i _=>by ring)
  change fixed-η+(∑ i,r i*(L i-pen (x i*x i)))+
    (1/2:ℝ)*(∑ i,∑ j,r i*r j*gram (x i) (x j))+
    reciprocalPoly s31HighN ξ (feature x r-fc)-
    max (reciprocalPoly s31HighN ξ (fl-fc)) (reciprocalPoly s31HighN ξ (fh-fc)) ≤ _
  rw [hw]
  unfold flow at hmin
  rw [hL] at hmin
  have hpc := reciprocal_physical_nonpos x p η m hη hphysical
  have hft := actual_feature_tile_nonpos (fc:=fc) (ξ:=ξ) hl hh
  linarith only [hpair,hmin,hpc,hft]


noncomputable def stripeLow (j : Fin 7) : ℝ := ![0.094,0.113,0.122,0.131,0.140,0.148,0.153] j
noncomputable def stripeHigh (j : Fin 7) : ℝ := ![0.113,0.122,0.131,0.140,0.148,0.153,0.158] j
noncomputable def stripeCenter (j : Fin 7) : ℝ := (stripeLow j+stripeHigh j)/2
noncomputable def stripeEta (j : Fin 7) : ℝ :=
  ![0.0099858,0.0319938,0.0588161,0.0938726,0.1293863,0.1560032,0.1733109] j
noncomputable def stripeXi (j : Fin 7) : ℝ :=
  ![0.0099923,0.0002487,-0.0002038,-0.0000043,-0.0000288,0.1987613,0.4129142] j

theorem stripeEta_nonneg (j : Fin 7) : 0≤stripeEta j := by
  fin_cases j <;> norm_num [stripeEta]

theorem actual_s31_high_stripe_two_original_labels
    (x common p : J→ℝ) (j : Fin 7) (q energy m fixed : ℝ)
    (hx : ∀ i,x i∈Set.Ioc (0:ℝ) 1) (hp : p∈meanSimplex (fun i=>A0 (x i)) (A0 q))
    (hl : stripeLow j≤feature x p) (hh : feature x p≤stripeHigh j)
    (hphysical : m*(∑ i,p i/x i)≤1) :
    let L := siteAffine x common energy (stripeEta j) m
    let C := fun r => fixed-stripeEta j+(∑ i,r i*(L i-pen (x i*x i)))+
      (1/2:ℝ)*(∑ i,∑ k,r i*r k*gram (x i) (x k))+
      reciprocalPoly s31HighN (stripeXi j) (feature x r-stripeCenter j)-
      max (reciprocalPoly s31HighN (stripeXi j) (stripeLow j-stripeCenter j))
        (reciprocalPoly s31HighN (stripeXi j) (stripeHigh j-stripeCenter j))
    ∃ r∈meanSimplex (fun i=>A0 (x i)) (A0 q), ((univ.filter (fun i=>0<r i)).card≤2) ∧
      C r≤fixed+linearWeighted (siteAffine x common energy 0 m) p-penaltyPair x p :=
  actual_s31_pair_form_reduces_to_two_labels x common p q (stripeCenter j) (stripeXi j)
    (stripeLow j) (stripeHigh j) energy (stripeEta j) m fixed hx hp hl hh
    (stripeEta_nonneg j) hphysical

/-- Actual reciprocal cap from the raw/fitted size-bias relation.
For raw weights take masses = rates. For fitted cells the mass is only
bounded by its retained positive rate. -/
theorem physical_reciprocal_from_size_bias
    (x masses raw p : J→ℝ) (m : ℝ)
    (hx : ∀ i,0<x i) (hmass : ∀ i,masses i≤x i) (hraw : ∀ i,0≤raw i)
    (hraw1 : ∑ i,raw i≤1) (hp : ∀ i,m*p i=raw i*masses i) :
    m*(∑ i,p i/x i)≤1 := by
  rw [mul_sum]
  apply le_trans _ hraw1
  apply sum_le_sum
  intro i _
  rw [←mul_div_assoc,hp]
  exact (div_le_iff₀ (hx i)).mpr (mul_le_mul_of_nonneg_left (hmass i) (hraw i))

end FranklS31ActualTileReduction
#print axioms FranklS31ActualTileReduction.actual_s31_two_original_labels

#print axioms FranklS31ActualTileReduction.actual_s31_pair_form_reduces_to_two_labels

#print axioms FranklS31ActualTileReduction.actual_s31_high_stripe_two_original_labels

#print axioms FranklS31ActualTileReduction.physical_reciprocal_from_size_bias
