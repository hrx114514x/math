import Suite.FKSSamplingDeterministicPick
import Suite.FKSSamplingThinningDenominator

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4900000
variable {E : Type} [LinearOrder E] [Fintype E]

def samplingPricedMoves (h : E→ℚ) (S : Finset (Finset E)) : Finset (Finset E×ℚ) :=
  S.image (fun m=>(m,samplingRatPrice h m))

def samplingPricedMax (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) : ℚ :=
  ((samplingPricedMoves h S).image Prod.snd).max' ((hs.image _).image _)

theorem sampling_priced_max_eq (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) :
    samplingPricedMax h S hs=samplingBestRatPrice h S hs := by
  unfold samplingPricedMax samplingBestRatPrice samplingPricedMoves
  have H : ((S.image fun m=>(m,samplingRatPrice h m)).image Prod.snd)=S.image (samplingRatPrice h) := by
    rw [Finset.image_image]
    rfl
  apply le_antisymm
  · exact Finset.le_max' _ _ (H ▸ Finset.max'_mem _ _)
  · exact Finset.le_max' _ _ (H.symm ▸ Finset.max'_mem _ _)

def samplingPricedTieKeys (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) : Finset (List E) :=
  let B := samplingPricedMax h S hs
  ((samplingPricedMoves h S).filter (fun a=>a.2=B)).image (fun a=>a.1.sort (·≤·))

theorem sampling_priced_tie_keys_eq (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) :
    samplingPricedTieKeys h S hs=samplingBestTieKeys h S hs := by
  ext key
  simp only [samplingPricedTieKeys,samplingBestTieKeys,sampling_priced_max_eq,Finset.mem_image,Finset.mem_filter,
    samplingPricedMoves]
  constructor
  · rintro ⟨v,⟨⟨a,ha,H⟩,hP⟩,hKey⟩
    subst v
    exact ⟨a,⟨ha,hP⟩,hKey⟩
  · rintro ⟨a,⟨ha,hP⟩,hKey⟩
    exact ⟨(a,samplingRatPrice h a),⟨⟨a,ha,rfl⟩,hP⟩,hKey⟩

/-- Same lexicographic winner as the actual selector, with prices cached
so a sum is evaluated only once per emitted matching. The charge
includes conservative pairwise rational dedup, maximum and tie tests. -/
def samplingPickBestCharged (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) :
    Finset E×ℕ :=
  let keys := samplingPricedTieKeys h S hs
  have hK : keys.Nonempty :=
    by
      change (samplingPricedTieKeys h S hs).Nonempty
      rw [sampling_priced_tie_keys_eq h S hs]
      exact samplingBestTieKeys_nonempty h S hs
  ((keys.min' hK).toFinset,(∑ m∈S,m.card)+2*S.card^2+2*S.card)

theorem sampling_pick_best_charged_result (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) :
    (samplingPickBestCharged h S hs).1=samplingPickBest h S hs := by
  have hMin (U W : Finset (List E)) (Heq : U=W) (hU : U.Nonempty) (hW : W.Nonempty) :
      U.min' hU=W.min' hW := by
    subst W
    rfl
  unfold samplingPickBestCharged samplingPickBest
  exact congrArg List.toFinset (hMin _ _ (sampling_priced_tie_keys_eq h S hs) _ _)

theorem sampling_pick_best_charged_budget (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) :
    (samplingPickBestCharged h S hs).2≤S.card*Fintype.card E+2*S.card^2+2*S.card := by
  change (∑ m∈S,m.card)+2*S.card^2+2*S.card≤_
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _m∈S,Fintype.card E := Finset.sum_le_sum (fun _ _=>Finset.card_le_univ _)
    _ = _ := by simp

/-- Every partial score sum stays on the common price grid and is
between zero and the number of scanned edges. -/
theorem sampling_price_on_grid (h : E→ℚ) (D : ℕ) (hGrid : ∀ e,denominatorGrid D (h e))
    (hh : ∀ e,0≤h e∧h e≤1) (m : Finset E) :
    denominatorGrid D (samplingRatPrice h m) ∧
      0≤samplingRatPrice h m ∧ samplingRatPrice h m≤(m.card:ℚ) := by
  unfold samplingRatPrice
  refine ⟨?_,Finset.sum_nonneg (fun e _=>(hh e).1),?_⟩
  · induction m using Finset.induction_on with
    | empty => simpa using denominatorGrid_zero D
    | @insert e m he ih =>
      rw [Finset.sum_insert he]
      exact denominatorGrid_add (hGrid e) ih
  · calc
      _ ≤ ∑ _e∈m,(1:ℚ) := Finset.sum_le_sum (fun e _=>(hh e).2)
      _ = _ := by simp

theorem sampling_price_reduced_width (h : E→ℚ) (D : ℕ) (hD : 0<D)
    (hGrid : ∀ e,denominatorGrid D (h e)) (hh : ∀ e,0≤h e∧h e≤1) (m : Finset E) :
    ((samplingRatPrice h m).den≤D) ∧
      0≤(samplingRatPrice h m).num ∧ (samplingRatPrice h m).num≤(m.card*D:ℕ) := by
  obtain ⟨⟨p,hp⟩,hN,hB⟩ := sampling_price_on_grid h D hGrid hh m
  let q := samplingRatPrice h m
  have hDq : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
  have H : q=Rat.divInt p (D:ℤ) := by
    rw [Rat.divInt_eq_div,Int.cast_natCast]
    exact (eq_div_iff hDq).mpr hp
  have hDen : q.den≤D := Nat.le_of_dvd hD (by rw [H]; exact Int.ofNat_dvd.mp (Rat.den_dvd p D))
  have hNum : 0≤q.num := Rat.num_nonneg.mpr hN
  have hQd : (0:ℚ)<q.den := by exact_mod_cast q.den_pos
  have hW : (q.num:ℚ)≤(m.card:ℚ)*(q.den:ℚ) := by
    apply (div_le_iff₀ hQd).mp
    rw [Rat.num_div_den]
    exact hB
  refine ⟨hDen,hNum,?_⟩
  have HH : (q.num:ℚ)≤((m.card*D:ℕ):ℚ) := by
    exact hW.trans (by simpa using mul_le_mul_of_nonneg_left (show (q.den:ℚ)≤D by exact_mod_cast hDen) (by positivity : (0:ℚ)≤m.card))
  exact_mod_cast HH

#print axioms sampling_pick_best_charged_result
#print axioms sampling_pick_best_charged_budget
#print axioms sampling_price_reduced_width
end FKS
