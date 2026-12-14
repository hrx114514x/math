import Suite.FranklV10ShiftSurprisal
import Suite.FranklV10ShiftMarkedLaw

namespace FranklV10ShiftRegularization
open Finset Filter Real FranklV10ShiftRows FranklV10ShiftSmoothRates FranklV10ShiftSmoothedLaw
open FranklV10ShiftLargeTensor FranklV10ShiftSurprisal FranklV10ShiftLimit
open FranklV10ShiftMarkerSupport FranklV10ShiftMarkedRows FranklV10ShiftMarkedLaw
open FranklV10ShiftTensor FranklV10Coupling FranklV10MaskedJointChain FranklV10MaskedCoarsen
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exact equal-frequency estimate needed for the marked output:
a common cap on its pointwise surprisal is at least (1+g) times its entropy. -/
def EqualFrequencyEstimate (I : Type*) [Fintype I] [DecidableEq I] (c g : ℝ) : Prop :=
  ∀ (k : ℕ) (S : Finset (Fin k→I→Bool×Bool)) (p : (Fin k→I→Bool×Bool)→ℝ) (D : ℝ),
    (∀ x∈S,∀ y∈S,orMarked x y∈S) →
    (∀ x, x∈S → 0<p x) → (∀ x, x∉S → p x=0) →
    (∑ x,p x=1) →
    (∀ r i, rate p (fun x => (x r i).1)=c ∧ rate p (fun x => (x r i).2)=c) →
    (∀ x∈S,-log (p x)≤D) → (1+g)*categoricalEntropy p≤D

theorem sum_supported {A : Type*} [Fintype A] (S : Finset A) (p : A→ℝ)
    (hp : ∀ x,x∉S→p x=0) : ∑ x∈S,p x=∑ x,p x :=
  sum_subset (subset_univ _) (fun x _ hx => hp x hx)

theorem obs_id_supported {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (p : A→ℝ) (hp : ∀ x,x∉S→p x=0) :
    obsEntropy S p id=categoricalEntropy p := by
  unfold obsEntropy categoricalEntropy
  apply sum_congr rfl
  intro x _
  congr 1
  unfold fiberMass
  by_cases hx : x∈S
  · rw [show S.filter (fun w => id w=x)={x} by ext w; simp only [mem_filter,mem_singleton,id_eq]; aesop]
    simp
  · rw [show S.filter (fun w => id w=x)=∅ by ext w; simp; rintro hw rfl; exact hx hw]
    simp [hp x hx]

/-- Complete weighted regularization (SHIFT §1), conditional only on its stated
equal-frequency maximum-surprisal estimate. The smoothing and marker law are
constructed from the original finite law inside the theorem. -/
theorem weighted_regularization (F : Finset (Word I)) (p : Word I→ℝ) (c g : ℝ)
    (hF : ∀ ⦃x y : Word I⦄,x∈F→y∈F→(fun i => x i || y i)∈F)
    (hN : F.Nonempty) (hp : ∀ x,0≤p x) (hP : ∑ x,p x=1)
    (hS : ∀ x,x∉F→p x=0) (hcap : ∀ i,rate p (fun x => x i)≤c)
    (hc : 0<c) (hc' : c<1/2) (hg : 0≤1+g)
    (hregular : EqualFrequencyEstimate I c g) :
    (1+g)*categoricalEntropy p≤log (F.card:ℝ) := by
  have hN₁ : 1≤(F.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hN
  apply polynomial_overhead_disappears (D := (Fintype.card I:ℝ))
    (A := 2*(Fintype.card I:ℝ)+1) (B := log (2/c)) hN₁
  filter_upwards [eventually_marker_parameters hc hc' (Fintype.card I)] with k hk
  obtain ⟨hk,hfactor,hmarkers⟩ := hk
  let S := smoothedSupport F k
  let Q := actualSmoothLaw F p k c
  let r₀ : Fin k := ⟨0,hk⟩
  let ρ := fun i => rate Q (fun x => x r₀ i)
  let b := fun i => FranklV10ShiftMarkers.bump c (ρ i)
  let δ := (1:ℝ)/(k:ℝ)^2
  let P := markedProbability S Q b δ
  let a := c/(2*(k:ℝ)*S.card)
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hC : 0<(S.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨zeroRows I k,mem_insert_self _ _⟩)
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨hq,hQ,hQsupport,hfloor,hentropy⟩ :=
    actualSmoothLaw_spec F p k c hk hc (by linarith) hp hP hS
  have hρ (i : I) : 0≤ρ i ∧ ρ i≤c-c/(2*(k:ℝ)) :=
    actual_smooth_rate_slack F p hp hP hk c hc.le r₀ i (hcap i)
  have hb₀ (i : I) : 2*δ≤b i := (hmarkers _ (hρ i).1 (hρ i).2).1
  have hb₁ (i : I) : 2*b i≤1 := (hmarkers _ (hρ i).1 (hρ i).2).2
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hQ' : ∑ x∈S,Q x=1 :=
    (sum_supported S Q (fun x hx => (hQsupport x).2 hx)).trans hQ
  have hP' : ∑ x,P x=1 := marked_law_normalized S Q b δ hQ'
  have hPfloor (x) (hx : x∈markedImage S) :
      δ^(Fintype.card I)*a≤P x :=
    marked_output_atom_floor S Q b δ a ha.le hfloor hδ.le hb₀ hb₁ hx
  have hPpos (x) (hx : x∈markedImage S) : 0<P x :=
    (mul_pos (pow_pos hδ _) ha).trans_le (hPfloor x hx)
  have hPfreq (r) (i) : rate P (fun x => (x r i).1)=c ∧ rate P (fun x => (x r i).2)=c := by
    apply marked_law_frequency S Q c δ ρ hQ' (by linarith)
    · exact fun j => ⟨(hρ j).1,(hρ j).2.trans (sub_le_self _ (by positivity))⟩
    · intro t j
      rw [eventMass_eq_rate S Q (fun x hx => (hQsupport x).2 hx)]
      exact (actual_smooth_rate_formula F p hP hk c t r₀ j).trans
        (actual_smooth_rate_formula F p hP hk c r₀ r₀ j).symm
  have hPH : (1-(Fintype.card I:ℝ)*δ)*categoricalEntropy Q≤categoricalEntropy P := by
    have hh := marked_rows_retain_entropy S Q b δ (fun x _ => hq x) hQ' hδ.le hb₀ hb₁
    rw [obs_id_supported S Q (fun x hx => (hQsupport x).2 hx)] at hh
    exact hh
  have hNC : (S.card:ℝ)≤(F.card:ℝ)^k+1 := by
    exact_mod_cast smoothedSupport_card F k
  let D := log ((F.card:ℝ)^k+1)+(2*(Fintype.card I:ℝ)+1)*log (k:ℝ)+log (2/c)
  have hD (x) (hx : x∈markedImage S) : -log (P x)≤D :=
    marked_surprisal_nat_cap hk hc (by positivity) hC hNC (hPfloor x hx)
  have hreg := hregular k (markedImage S) P D
    (marked_image_union_closed S (fun _ hx _ hy => smoothedSupport_union_closed F k hF hx hy))
    hPpos (marked_law_zero_off S Q b δ) hP' hPfreq hD
  have he : (Fintype.card I:ℝ)*δ=(Fintype.card I:ℝ)/(k:ℝ)^2 := by simp [δ,div_eq_mul_inv]
  rw [he] at hPH
  calc
    _ = (1+g)*((1-(Fintype.card I:ℝ)/(k:ℝ)^2)*(((k:ℝ)-1)*categoricalEntropy p)) := by ring
    _ ≤ (1+g)*categoricalEntropy P := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hentropy hfactor).trans hPH) hg
    _ ≤ _ := hreg

end
end FranklV10ShiftRegularization
#print axioms FranklV10ShiftRegularization.weighted_regularization
