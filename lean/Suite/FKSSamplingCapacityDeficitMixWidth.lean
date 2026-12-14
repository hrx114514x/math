import Suite.FKSSamplingActualReducedRootsWidth
import Suite.FKSSamplingThinManyTraceWidth

namespace FKS
open LeanSuite.SamplingThinning
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {E V : Type} [LinearOrder E] [Fintype E] [DecidableEq V] [Fintype V]

/-- The literal deficit calculation, including its marginal scan and the
signed subtraction before the max-with-zero. -/
def samplingDeficitAmounts (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ) (e : E) : List ℚ :=
  let M := samplingMarginalCharged e L
  M.amounts ++ [y e+γ, y e+γ-M.value, max (y e+γ-M.value) 0]

theorem sampling_deficit_amounts_result (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ) (e : E) :
    samplingDeficitAmounts y L γ e =
      (samplingMarginalCharged e L).amounts ++
        [y e+γ,y e+γ-listSampleMarginal e L,samplingDeficitRat y L γ e] := by
  unfold samplingDeficitAmounts samplingDeficitRat
  dsimp only
  rw [sampling_marginal_charged_result]

theorem sampling_deficit_amounts_width (D : ℕ) (y : E→ℚ) (L : List (SamplingAtom E)) (γ : ℚ)
    (e : E) (hL : ∀ a∈L,denominatorGrid D a.1∧0≤a.1) (hT : total L≤1)
    (hy : denominatorGrid D (y e)∧0≤y e∧y e≤1)
    (hγ : denominatorGrid D γ∧0≤γ∧γ≤1) :
    ∀ z∈samplingDeficitAmounts y L γ e,denominatorGrid D z∧-1≤z∧z≤2 := by
  let M := samplingMarginalCharged e L
  have hM := sampling_marginal_charged_width e L D hL
  have hs := hM M.value (sampling_marginal_charged_mem e L)
  have ha := denominatorGrid_add hy.1 hγ.1
  have hb := denominatorGrid_sub ha hs.1
  have ha0 : 0≤y e+γ := add_nonneg hy.2.1 hγ.2.1
  have ha2 : y e+γ≤2 := by linarith only [hy.2.2,hγ.2.2]
  have hb1 : -1≤y e+γ-M.value := by linarith only [ha0,hs.2.2,hT]
  have hb2 : y e+γ-M.value≤2 := by linarith only [ha2,hs.2.1]
  intro z hz
  rcases List.mem_append.mp hz with hz|hz
  · obtain ⟨h0,h1,h2⟩ := hM z hz
    exact ⟨h0,by linarith only [h1],by linarith only [h2,hT]⟩
  · change z∈[y e+γ,y e+γ-M.value,max (y e+γ-M.value) 0] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨ha,by linarith only [ha0],ha2⟩
    · exact ⟨hb,hb1,hb2⟩
    · refine ⟨?_,le_trans (by norm_num) (le_max_right _ _),max_le hb2 (by norm_num)⟩
      rcases le_total (y e+γ-M.value) 0 with h|h
      · simpa only [max_eq_right h] using denominatorGrid_zero D
      · simpa only [max_eq_left h] using hb

/-- Unit-range atom weights of the literal affine mixture. -/
theorem sampling_actual_mix_unit (a : Finset E) (t : ℚ) (L : List (SamplingAtom E))
    (ht : 0≤t∧t≤1) (hL : ∀ p∈L,0≤p.1∧p.1≤1) :
    ∀ p∈mixLaw a t L,0≤p.1∧p.1≤1 := by
  intro p hp
  rw [mixLaw,List.mem_cons] at hp
  rcases hp with rfl|hp
  · exact ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact ⟨mul_nonneg (sub_nonneg.mpr ht.2) (hL r hr).1,
    (mul_le_of_le_one_left (hL r hr).1 (by linarith only [ht.1])).trans (hL r hr).2⟩

def samplingMixAmounts (t : ℚ) (L : List (SamplingAtom E)) : List ℚ :=
  t::(1-t)::L.map (fun p=>(1-t)*p.1)

def samplingSeriesAmounts (L : List (SamplingAtom E)) : List (Finset E×ℕ)→List ℚ
  | [] => []
  | (a,i)::s =>
    let t := (1/2:ℚ)^i
    samplingMixAmounts t L ++ samplingSeriesAmounts (mixLaw a t L) s

theorem sampling_mix_amounts_output (a : Finset E) (t : ℚ) (L : List (SamplingAtom E)) :
    (mixLaw a t L).map Prod.fst=t::(samplingMixAmounts t L).drop 2 := by
  simp [samplingMixAmounts,mixLaw,List.map_map,Function.comp_def]

theorem sampling_dyadic_ratio_unit (i : ℕ) : 0≤(1/2:ℚ)^i ∧ (1/2:ℚ)^i≤1 :=
  ⟨pow_nonneg (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem sampling_mix_amounts_width (L : List (SamplingAtom E)) (k i : ℕ)
    (hD : ∀ p∈L,dyadic k p.1) (hL : ∀ p∈L,0≤p.1∧p.1≤1) :
    ∀ z∈samplingMixAmounts ((1/2:ℚ)^i) L,
      denominatorGrid (2^(k+i)) z∧0≤z∧z≤1 := by
  let t := (1/2:ℚ)^i
  have ht := sampling_dyadic_ratio_unit i
  have htg : denominatorGrid (2^(k+i)) t := denominatorGrid_dyadic (dyadic_new_atom k i)
  have h1 : denominatorGrid (2^(k+i)) 1 := ⟨(2^(k+i):ℕ),by simp⟩
  intro z hz
  change z∈t::(1-t)::L.map (fun p=>(1-t)*p.1) at hz
  simp only [List.mem_cons] at hz
  rcases hz with rfl|rfl|hz
  · exact ⟨htg,ht⟩
  · exact ⟨denominatorGrid_sub h1 htg,sub_nonneg.mpr ht.2,by linarith only [ht.1]⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  exact ⟨denominatorGrid_dyadic (dyadic_scaled (hD p hp)),
    mul_nonneg (sub_nonneg.mpr ht.2) (hL p hp).1,
    (mul_le_of_le_one_left (hL p hp).1 (by linarith only [ht.1])).trans (hL p hp).2⟩

theorem sampling_series_amounts_width (L : List (SamplingAtom E)) (k : ℕ)
    (hD : ∀ p∈L,dyadic k p.1) (hL : ∀ p∈L,0≤p.1∧p.1≤1)
    (s : List (Finset E×ℕ)) :
    ∀ z∈samplingSeriesAmounts L s, denominatorGrid (2^(k+(s.map Prod.snd).sum)) z ∧ 0≤z∧z≤1 := by
  induction s generalizing L k with
  | nil => simp [samplingSeriesAmounts]
  | cons mi s ih =>
    obtain ⟨m,i⟩ := mi
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨hG,hz0,hz1⟩ := sampling_mix_amounts_width L k i hD hL z hz
      exact ⟨denominatorGrid_multiple (pow_dvd_pow 2 (by simp)) hG,hz0,hz1⟩
    · simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using
        ih (mixLaw m ((1/2:ℚ)^i) L) (k+i) (mixLaw_dyadic m k i L hD)
          (sampling_actual_mix_unit m _ L (sampling_dyadic_ratio_unit i) hL) z hz

#print axioms sampling_deficit_amounts_width
#print axioms sampling_series_amounts_width
end FKS
