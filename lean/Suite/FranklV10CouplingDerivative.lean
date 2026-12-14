import Suite.FranklV10Coupling

namespace FranklV10CouplingDerivative
open Finset Real Set Filter FranklV10Coupling
open scoped Classical Topology
noncomputable section
variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
variable [Nonempty X] [PartialOrder X]

def mix (K L : Kernel X) (t : ℝ) : Kernel X :=
  fun x y => (1-t)*K x y+t*L x y

theorem mix_feasible {K L : Kernel X} (hK : K∈admissibleKernel X)
    (hL : L∈admissibleKernel X) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    mix K L t∈admissibleKernel X := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    have h := hK.1 x y
    have h' := hL.1 x y
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') h.1) (mul_nonneg ht h'.1)
    · have h₁ := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr ht')
      have h₂ := mul_le_mul_of_nonneg_left h'.2 ht
      dsimp [mix]
      linarith
  · intro x
    dsimp [mix]
    rw [sum_add_distrib,← mul_sum,← mul_sum,hK.2.1,hL.2.1]
    ring
  · intro x y h
    simp [mix,hK.2.2 _ _ h,hL.2.2 _ _ h]

theorem law_mix (prof : X→P) (K L : Kernel X) (t : ℝ) (z : P) :
    law prof (mix K L t) z=law prof K z+t*(law prof L z-law prof K z) := by
  unfold law
  have he (x y : X) :
      (if prof y=z then mix K L t x y else 0) =
        (1-t)*(if prof y=z then K x y else 0)+t*(if prof y=z then L x y else 0) := by
    by_cases h : prof y=z <;> simp [h,mix]
  simp_rw [he,sum_add_distrib,← mul_sum]
  ring

theorem entropy_path_derivative (prof : X→P) (δ : ℝ) (hδ : 0<δ) (K L : Kernel X)
    (hK : K∈admissibleKernel X) :
    HasDerivAt (fun t : ℝ => entropy prof δ (mix K L t))
      (∑ z,(-log (law prof K z+δ)-1)*(law prof L z-law prof K z)) 0 := by
  simp_rw [entropy,law_mix]
  apply HasDerivAt.sum
  intro z _
  let p := law prof K z
  let d := law prof L z-p
  let g := fun t : ℝ => p+t*d+δ
  have hpg : (g 0) = p+δ := by dsimp [g]; ring
  have hp : 0<p+δ := add_pos_of_nonneg_of_pos (law_nonneg hK z) hδ
  have hg : HasDerivAt g d 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).mul_const d).const_add p).add_const δ) using 1 <;> simp
  have hn := (entropyTerm_deriv (show g 0≠0 by simpa [hpg] using hp.ne')).comp 0 hg
  rw [hpg] at hn
  exact hn

theorem entropy_first_order {prof : X→P} {δ : ℝ} (hδ : 0<δ) {K L : Kernel X}
    (hK : K∈admissibleKernel X) (hL : L∈admissibleKernel X)
    (hmax : IsMaxOn (entropy prof δ) (admissibleKernel X) K) :
    (∑ z,(-log (law prof K z+δ)-1)*(law prof L z-law prof K z)) ≤ 0 := by
  let f := fun t : ℝ => entropy prof δ (mix K L t)
  have hd := (entropy_path_derivative prof δ hδ K L hK).tendsto_slope_zero_right
  change Tendsto (fun t : ℝ => t⁻¹ • (f (0+t)-f 0)) (𝓝[>] 0) _ at hd
  apply le_of_tendsto hd
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, t<1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  filter_upwards [hb,hp] with t ht₁ ht₀
  have hm := hmax (mix_feasible hK hL ht₀.le ht₁.le)
  change f t≤entropy prof δ K at hm
  have he : mix K L 0=K := by funext x y; simp [mix]
  have hb₀ : f 0=entropy prof δ K := by simp [f,he]
  rw [zero_add,hb₀,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht₀.le) (sub_nonpos.mpr hm)

/-- Smoothed profile law at a regularized-entropy optimum. Its cross-entropy
linear functional is maximized by the very same actual coupling. -/
theorem cross_entropy_optimal {prof : X→P} {δ : ℝ} (hδ : 0<δ) {K L : Kernel X}
    (hK : K∈admissibleKernel X) (hL : L∈admissibleKernel X)
    (hmax : IsMaxOn (entropy prof δ) (admissibleKernel X) K) :
    let C := 1+(Fintype.card P:ℝ)*δ
    (∑ z, law prof L z*(-log ((law prof K z+δ)/C))) ≤
      ∑ z, law prof K z*(-log ((law prof K z+δ)/C)) := by
  dsimp only
  let C := 1+(Fintype.card P:ℝ)*δ
  have hC : 0<C := by dsimp [C]; positivity
  have ht := entropy_first_order hδ hK hL hmax (prof := prof)
  have hE (M : Kernel X) (hM : M∈admissibleKernel X) :
      (∑ z, law prof M z*(-log ((law prof K z+δ)/C))) =
        (∑ z, law prof M z*(-log (law prof K z+δ)))+log C := by
    have hx z : 0<law prof K z+δ := add_pos_of_nonneg_of_pos (law_nonneg hK z) hδ
    simp_rw [log_div (hx _).ne' hC.ne']
    have he (z : P) : law prof M z*(-(log (law prof K z+δ)-log C)) =
        law prof M z*(-log (law prof K z+δ))+law prof M z*log C := by ring
    simp_rw [he]
    rw [sum_add_distrib,← sum_mul,law_sum hM,one_mul]
  change (∑ z, law prof L z*(-log ((law prof K z+δ)/C))) ≤ _
  rw [hE L hL,hE K hK]
  have he (z : P) : (-log (law prof K z+δ)-1)*(law prof L z-law prof K z) =
      law prof L z*(-log (law prof K z+δ))-law prof K z*(-log (law prof K z+δ)) -
        law prof L z+law prof K z := by ring
  simp_rw [he] at ht
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,law_sum hL,law_sum hK] at ht
  linarith

end
end FranklV10CouplingDerivative
#print axioms FranklV10CouplingDerivative.cross_entropy_optimal
