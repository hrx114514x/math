import Suite.FKSSamplingReducedLawRootsGrid
import Suite.FKSSamplingOracleHalvingCharge
import Suite.FKSSamplingOuterMixture

namespace FKS
open LeanSuite.SamplingThinning
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]
set_option linter.unusedSectionVars false

theorem sampling_grid_rat_den (q : ℚ) : denominatorGrid q.den q := by
  have h : (q.den:ℚ)≠0 := by exact_mod_cast q.den_pos.ne'
  refine ⟨q.num,(eq_div_iff h).mp ?_⟩
  exact (Rat.num_div_den q).symm

/-- Every actual visited reduced law admits the same grid envelope.
Every price, threshold, partial score and clip intermediate of each
nonterminal update then has the local certified range. The exact
halving loop adds just one fixed-parameter denominator factor. -/
theorem sampling_reduced_roots_operation_width (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (L : List (SamplingAtom E)) (n B N k G : ℕ) (hn : 2≤n) (e₀ : E)
    (hnE : Fintype.card E≤n) (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i∧y i≤1)
    (hL : SamplingListProbability ed L) (hRed : HasReducedSamplingGap ed x n)
    (hne : ∀ e,(ed e).Nonempty)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hStable : ∀ L, SamplingListProbability ed L→∀ h : E→ℝ, (∀ e,0≤h e) →
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n)
    (hGrid : ∀ a∈L,dyadic k a.1) (hG : 0<G) (hYG : ∀ e,denominatorGrid G (y e)) :
    let γ := samplingGammaRat n
    let a := samplingKappaRat n/(n:ℚ)
    let D := 2^(k+B*N)*(G*γ.den)
    ∀ T∈samplingReducedLawRoots ed y n B e₀ N L,
      let δ := samplingDeficitMaximum y T γ e₀
      let h (e : E) := samplingDeficitRat y T γ e/δ
      (∀ p∈T,denominatorGrid D p.1) ∧
      (∀ q∈(samplingHalvingsCharged (a*δ) B).2.2,denominatorGrid (a.den*D) q∧0≤q∧q≤2) ∧
      (¬δ≤γ/2 →
      ∃ P : ℕ,0<P∧P≤2*D ∧
        (∀ e,0≤h e∧h e≤1∧denominatorGrid P (h e)) ∧
        (∀ τ∈samplingRatThresholds h,denominatorGrid P τ∧0≤τ∧τ≤(Fintype.card E+1:ℕ)) ∧
        (∀ m : Finset E,(samplingRatPrice h m).den≤P ∧
          0≤(samplingRatPrice h m).num ∧ (samplingRatPrice h m).num≤(m.card*P:ℕ)) ∧
        ∀ q∈(samplingSortedClipCharged y T).amounts,denominatorGrid D q∧0≤q∧q≤1) := by
  classical
  intro γ a D T hT δ h
  obtain ⟨hLaw,hDy⟩ := sampling_reduced_law_roots_grid ed x y L n B N k hn e₀ hnE hY hy hL hRed hne
    hExp hStable hGrid T hT
  have hTD (p : SamplingAtom E) (hp : p∈T) : denominatorGrid D p.1 :=
    denominatorGrid_multiple (Nat.dvd_mul_right _ _) (hDy p hp)
  have hYD (e : E) : denominatorGrid D (y e) :=
    denominatorGrid_multiple ((Nat.dvd_mul_right G γ.den).trans (Nat.dvd_mul_left _ _)) (hYG e)
  have hγ : denominatorGrid D γ :=
    denominatorGrid_multiple ((Nat.dvd_mul_left γ.den G).trans (Nat.dvd_mul_left _ _)) (sampling_grid_rat_den γ)
  have hD : 0<D := Nat.mul_pos (by positivity) (Nat.mul_pos hG γ.den_pos)
  have hδ :
      δ∈Finset.univ.image (samplingDeficitRat y T γ) := Finset.max'_mem _ _
  obtain ⟨e,_,he⟩ := Finset.mem_image.mp hδ
  have hδD : denominatorGrid D δ := by
    rw [← he]
    exact sampling_deficit_rat_grid D y T γ hYD hTD hγ e
  have hδR : 0≤δ ∧ δ≤2 := by
    rw [← he]
    unfold samplingDeficitRat
    have hΓ := (sampling_rational_update_parameter_bounds n hn).1.2
    have hM := (actual_sampling_list_marginal_between_zero_one ed T hLaw.1 hLaw.2 e).1
    exact ⟨le_max_right _ _,max_le (by linarith only [hΓ,hM,(hy e).2]) (by norm_num)⟩
  have ha : 0≤a∧a≤1 := by
    have H := (sampling_rational_update_parameter_bounds n hn).2.1
    have hnQ : (2:ℚ)≤n := by exact_mod_cast hn
    refine ⟨div_nonneg H.1.le (by linarith only [hnQ]),?_⟩
    exact (div_le_one (by linarith only [hnQ])).mpr (by linarith only [H.2,hnQ])
  have Hhalv := sampling_halvings_charged_width (a*δ) B (a.den*D)
    (sampling_grid_mul _ _ _ _ (sampling_grid_rat_den a) hδD)
    ⟨mul_nonneg ha.1 hδR.1,(mul_le_of_le_one_left hδR.1 ha.2).trans hδR.2⟩
  exact ⟨hTD,Hhalv,fun H=>sampling_actual_oracle_update_width ed y T n hn e₀ D hD hLaw
    hTD (fun e=>⟨hYD e,hy e⟩) hγ H⟩
#print axioms sampling_reduced_roots_operation_width
end FKS
