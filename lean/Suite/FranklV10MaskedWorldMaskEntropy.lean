import Suite.FranklV10MaskedWorldExpect
import Suite.FranklV10MaskedConcreteTotal
import Suite.FranklV10MaskedInformation

namespace FranklV10MaskedWorldMaskEntropy
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
open FranklV10MaskedTraceProduct FranklV10MaskedWorld FranklV10MaskedSiteTower FranklV10MaskedCoarsenTower
open FranklV10MaskedWorldExpect FranklV10MaskedConcreteTotal FranklV10MaskedInformation
noncomputable section
variable {U V : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def maskedBits (X : Words U) (Y : Words V) (u : U) (v : V) (k : ℕ) :=
  X.bit u k && Y.bit v k

def maskEntropy (X : Words U) (Y : Words V) (n : ℕ) (u : U) :=
  prefixEntropy Y.support Y.mass (maskedBits X Y u) n

theorem trace_masked (X : Words U) (Y : Words V) (u : U) (v : V) (k : ℕ) :
    trace (maskedBits X Y u) k v=zipHistory k (trace X.bit k u) (trace Y.bit k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (trace (maskedBits X Y u) k v,X.bit u k && Y.bit v k) =
      (zipHistory k (trace X.bit k u) (trace Y.bit k v),X.bit u k && Y.bit v k)
    rw [ih]

theorem mask_entropy_conditional (X : Words U) (Y : Words V) (n : ℕ) (u : U) :
    maskEntropy X Y n u = ∑ k : Fin n,
      if X.bit u k=true then
        conditionalEntropy Y.support Y.mass (fun v => Y.bit v k)
          (fun v => zipHistory k (trace X.bit k u) (trace Y.bit k v))
      else 0 := by
  unfold maskEntropy
  rw [concrete_entropy_chain Y.support Y.mass (maskedBits X Y u) Y.nn Y.prob n,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  by_cases hh : X.bit u k=true
  · rw [if_pos hh]
    unfold conditionalEntropy
    simp only [← trace_masked X Y u _ k,fiber_prefix]
    apply sum_congr rfl
    intro b _
    have hf : Y.support.filter (fun v => Y.bit v k=true) =
        Y.support.filter (fun v => maskedBits X Y u v k=true) := by
      ext v
      simp [maskedBits,hh]
    have hApp := fiber_appended Y.support Y.mass (maskedBits X Y u) k b
    rw [fiber_prefix] at hApp
    rw [hf,hApp]
  · rw [if_neg hh]
    have he : X.bit u k=false := Bool.eq_false_iff.mpr hh
    apply sum_eq_zero
    intro b _
    have hz : appendedMass Y.support Y.mass (maskedBits X Y u) k b true=0 := by
      unfold appendedMass FranklV10MaskedProduct.eventMass
      apply sum_eq_zero
      intro v _
      simp [maskedBits,he]
    simp [hz,bitEntropy,FranklV10Coupling.entropyTerm,log_one]

theorem expected_mask_entropy (X : Words U) (Y : Words V) (n : ℕ) :
    (∑ j : Cell n,outer X Y j*xForecast X j*bitEntropy (zForecast Y j)) =
      ∑ u∈X.support,X.mass u*maskEntropy X Y n u := by
  simp_rw [mask_entropy_conditional,mul_sum]
  rw [sum_comm,Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  let M := fiberMass X.support X.mass (trace X.bit k)
  let S := X.support.filter (fun u => X.bit u k=true)
  let Q := fiberMass S X.mass (trace X.bit k)
  let F := fun a : History k =>
    conditionalEntropy Y.support Y.mass (fun v => Y.bit v k)
      (fun v => zipHistory k a (trace Y.bit k v))
  have hcell (a b : History k) :
    outer X Y (n := n) ⟨k,a,b⟩*xForecast X ⟨k,a,b⟩*bitEntropy (zForecast Y ⟨k,a,b⟩) =
      Q a*(fiberMass Y.support Y.mass (fun v => zipHistory k a (trace Y.bit k v)) b*
        bitEntropy (fiberMass (Y.support.filter (fun v => Y.bit v k=true)) Y.mass
          (fun v => zipHistory k a (trace Y.bit k v)) b /
          fiberMass Y.support Y.mass (fun v => zipHistory k a (trace Y.bit k v)) b)) := by
    rw [zForecast_actual]
    let obs' := fun v => zipHistory k a (trace Y.bit k v)
    let T := fiberMass Y.support Y.mass obs' b
    let E := bitEntropy (fiberMass (Y.support.filter (fun v => Y.bit v k=true)) Y.mass obs' b/T)
    unfold outer
    change M a*T*(Q a/M a)*E = Q a*(T*E)
    by_cases hm : M a=0
    · have hn : 0≤Q a := mass_nonneg _ _ _ _ (fun u hu => X.nn u (mem_filter.mp hu).1)
      have hq : Q a≤M a := mass_mono _ _ _ _ _ X.nn (filter_subset _ _)
      have hQ : Q a=0 := le_antisymm (hq.trans (le_of_eq hm)) hn
      simp [hm,hQ]
    · field_simp <;> ring
  simp_rw [hcell,← mul_sum]
  change (∑ a : History k,Q a*F a) =
    ∑ u∈X.support,X.mass u*(if X.bit u k=true then F (trace X.bit k u) else 0)
  have hright : (∑ u∈X.support,X.mass u*(if X.bit u k=true then F (trace X.bit k u) else 0)) =
      ∑ u∈S,X.mass u*F (trace X.bit k u) := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases hb : X.bit u k=true <;> simp [hb]
  rw [hright]
  rw [← sum_fiberwise_of_maps_to
    (show S.toSet.MapsTo (trace X.bit k) (univ : Finset (History k)) by intro _ _; simp)
    (fun u => X.mass u*F (trace X.bit k u))]
  apply sum_congr rfl
  intro a _
  unfold Q fiberMass
  rw [sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [(mem_filter.mp hu).2]

/-- The manuscript's exact entropy deficit gain (2): expected masked
subset entropy minus the frequency-weighted full conditional entropy. -/
theorem gain_is_entropy_gap (X : Words U) (Y : Words V) (n : ℕ) :
    gain X Y n = (∑ u∈X.support,X.mass u*maskEntropy X Y n u) -
      ∑ k : Fin n,
        (∑ u∈X.support.filter (fun u => X.bit u k=true),X.mass u)*
        (∑ v∈Y.support,Y.mass v*bitEntropy (fullForecast Y.support Y.mass Y.bit k v)) := by
  unfold gain
  simp_rw [mul_sub,sum_sub_distrib]
  rw [expected_mask_entropy,expectation_weighted_forecast X Y n (fun _ => bitEntropy)]

end
end FranklV10MaskedWorldMaskEntropy
#print axioms FranklV10MaskedWorldMaskEntropy.gain_is_entropy_gap
