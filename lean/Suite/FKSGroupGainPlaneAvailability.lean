import Suite.FKSGroupGainPlaneHit
import Suite.FKSGroupGainPlaneRestoreRows
import Suite.FKSGroupGainPlaneCoefficients

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2650000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_plane_line_demands_bounds (ed : E→Finset V) (x : E→ℝ) (S : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (hx : Feasible ed x) (hβ0 : 0≤rankFactor k-∑ e∈S,x e)
    (hβ : rankFactor k-∑ e∈S,x e≤(64/10^6)/(k:ℝ)) :
    let β := rankFactor k-∑ e∈S,x e
    (∀ e∈S,(999/1000:ℝ)/(k:ℝ)^2≤gainPlaneLineDemand ed x S k e) ∧
    (∑ e∈S,gainPlaneLineDemand ed x S k e)≤1-(discount k-1/(2*(k:ℝ)^2))*β := by
  classical
  intro β
  have hk : 2≤k := hK ▸ P.two_le
  have hkR : (2:ℝ)≤k := by exact_mod_cast hk
  have hk0 : 0<(k:ℝ) := by linarith only [hkR]
  have hA : 1/(k:ℝ)≤discount k := by
    unfold discount
    exact one_div_le_one_div_of_le (rankFactor_pos (by omega)) (sampling_rankFactor_le_rank hk)
  refine ⟨?_,?_⟩
  · intro e he
    have HR := P.rank_exact (⟨e,he⟩ : ↥S)
    change (ed e).card=P.k at HR
    rw [hK] at HR
    have E := (actual_plane_each_line_near_uniform _ (fun j : ↥S=>x j.1) k P hK
      (plane_finset_restricted_feasible ed x S hx) ⟨e,he⟩).1
    dsimp only at E
    rw [← Finset.sum_subtype S (fun _=>Iff.rfl) x] at E
    have HX : (999/1000:ℝ)/(k:ℝ)≤x e := by
      have HB : (64/10^6:ℝ)/(k:ℝ)≤(1/1000:ℝ)/(k:ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hk0.le
      have HC : (1:ℝ)/k-(1/1000:ℝ)/k=(999/1000:ℝ)/k := by ring
      linarith only [E,hβ,HB,HC]
    have HQ : (999/1000:ℝ)/(k:ℝ)^2=(1/(k:ℝ))*((999/1000:ℝ)/k) := by ring
    rw [HQ]
    unfold gainPlaneLineDemand edgeMass
    rw [HR]
    exact (mul_le_mul hA HX (by positivity) (sampling_discount_nonneg (by omega))).trans
      (le_add_of_nonneg_right (div_nonneg hβ0 (by positivity)))
  · unfold gainPlaneLineDemand
    rw [Finset.sum_add_distrib,plane_line_discount_total ed x S k P hK,Finset.sum_const,nsmul_eq_mul]
    change 1-discount k*β+(S.card:ℝ)*(β/(4*(k:ℝ)^4)) ≤ _
    have HC : S.card≤k*k := by
      rw [(gain_plane_square ed S k P hK).1]
      have H : k-1+1=k := by omega
      nlinarith only [H,hk]
    have HF : (S.card:ℝ)≤(k:ℝ)^2 := by exact_mod_cast (show S.card≤k^2 from by simpa [pow_two] using HC)
    have HT := mul_le_mul_of_nonneg_right HF (div_nonneg hβ0 (show 0≤4*(k:ℝ)^4 by positivity))
    have HE : (k:ℝ)^2*(β/(4*(k:ℝ)^4))=β/(4*(k:ℝ)^2) := by field_simp; ring
    rw [HE] at HT
    have Hβ : 0≤β/(4*(k:ℝ)^2) := div_nonneg hβ0 (by positivity)
    have HQ : (discount k-1/(2*(k:ℝ)^2))*β=discount k*β-2*(β/(4*(k:ℝ)^2)) := by ring
    rw [HQ]
    linarith only [HT,Hβ]

theorem gain_plane_light_available_demand (ed : E→Finset V) (x : E→ℝ) (S m : Finset E) (k : ℕ)
    (P : SupportedPlane (fun e : ↥S=>ed e.1) (fun _=>1/(k:ℝ))) (hK : P.k=k)
    (f : E) (hfm : f∈m) (hTouch : planeTouches ed S f)
    (hUnique : (planeTouchSet ed S m).card≤1)
    (hLight : ((planeGround ed S∩ed f).card:ℝ)<(k:ℝ)/4)
    (hd : ∀ e∈S,(999/1000:ℝ)/(k:ℝ)^2≤gainPlaneLineDemand ed x S k e) :
    (1/2:ℝ)≤∑ e : ↥S,if planeLineAvailable ed m e.1 then gainPlaneLineDemand ed x S k e.1 else 0 := by
  classical
  let hit := S.filter (fun e=>(ed f∩ed e).Nonempty)
  let av := planeAvail ed S m
  have ha (e : E) (he : e∈S) : planeLineAvailable ed m e ↔ ¬(ed f∩ed e).Nonempty := by
    constructor
    · intro H HM
      exact (Finset.not_disjoint_iff_nonempty_inter.mpr HM) (H f hfm).symm
    · intro H g hg
      by_contra hD
      obtain ⟨v,hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hD
      obtain ⟨hve,hvg⟩ := Finset.mem_inter.mp hv
      have HT : planeTouches ed S g := ⟨v,Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨e,he,hve⟩,hvg⟩⟩
      have HG : g=f := Finset.card_le_one.mp hUnique g (Finset.mem_filter.mpr ⟨hg,HT⟩)
        f (Finset.mem_filter.mpr ⟨hfm,hTouch⟩)
      subst g
      exact H ⟨v,Finset.mem_inter.mpr ⟨hvg,hve⟩⟩
  have HE : av=S.filter (fun e=>¬(ed f∩ed e).Nonempty) := by
    ext e
    unfold av planeAvail
    simp only [Finset.mem_filter]
    exact and_congr_right (ha e)
  have HCard : hit.card+av.card=S.card := by
    unfold hit
    rw [HE]
    have HD : Disjoint (S.filter (fun e=>(ed f∩ed e).Nonempty))
        (S.filter (fun e=>¬(ed f∩ed e).Nonempty)) :=
      Finset.disjoint_left.mpr (fun e h₁ h₂=>(Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2)
    rw [← Finset.card_union_of_disjoint HD]
    congr 1
    ext e
    by_cases H : (ed f∩ed e).Nonempty <;> simp only [Finset.mem_union,Finset.mem_filter,H,not_true_eq_false,not_false_eq_true,and_true,and_false,or_true,or_false,false_or]
  have HCard' : (hit.card:ℝ)+(av.card:ℝ)=S.card := by exact_mod_cast HCard
  have HG := gain_plane_lines_hit_count ed S k P hK f
  have hInt : (1:ℝ)≤(planeGround ed S∩ed f).card := by exact_mod_cast hTouch.card_pos
  have hk : (2:ℝ)≤k := by exact_mod_cast (hK ▸ P.two_le)
  have hk5 : (5:ℝ)≤k := by
    have H : (4:ℝ)<k := by linarith only [hInt,hLight]
    exact_mod_cast (show 5≤k from by exact_mod_cast H)
  have HC : (S.card:ℝ)=(k:ℝ)^2-(k:ℝ)+1 := by
    rw [(gain_plane_square ed S k P hK).1,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ((by decide : 1≤2).trans (hK ▸ P.two_le)),Nat.cast_one]
    ring
  have HD : (hit.card:ℝ)≤(k:ℝ)*((planeGround ed S∩ed f).card:ℝ) := by exact_mod_cast HG
  have HLT := mul_lt_mul_of_pos_left hLight (show 0<(k:ℝ) by linarith only [hk])
  have H5 := mul_le_mul_of_nonneg_left hk5 (show 0≤(k:ℝ) by linarith only [hk])
  have HAv : (11/20:ℝ)*(k:ℝ)^2≤av.card := by nlinarith only [HCard',HC,HD,HLT,H5]
  let q : ℝ := (999/1000:ℝ)/(k:ℝ)^2
  have Hq : 0≤q := by unfold q; positivity
  have HV := mul_le_mul_of_nonneg_right HAv Hq
  have HQ : (11/20:ℝ)*(k:ℝ)^2*q=(11/20:ℝ)*(999/1000) := by
    unfold q
    field_simp <;> ring
  rw [HQ] at HV
  have HSum : (av.card:ℝ)*q≤∑ e∈av,gainPlaneLineDemand ed x S k e := by
    calc
      _ = ∑ _e∈av,q := by simp [nsmul_eq_mul]
      _ ≤_ := Finset.sum_le_sum (fun e he=>hd e (Finset.mem_filter.mp he).1)
  have HEq : (∑ e : ↥S,if planeLineAvailable ed m e.1 then gainPlaneLineDemand ed x S k e.1 else 0) =
      ∑ e∈av,gainPlaneLineDemand ed x S k e := by
    rw [← Finset.sum_subtype S (fun _=>Iff.rfl)
      (fun e=>if planeLineAvailable ed m e then gainPlaneLineDemand ed x S k e else 0),← Finset.sum_filter]
    rfl
  rw [HEq]
  norm_num at HV
  linarith only [HV,HSum]

#print axioms gain_plane_line_demands_bounds
#print axioms gain_plane_light_available_demand
end
end FKS
