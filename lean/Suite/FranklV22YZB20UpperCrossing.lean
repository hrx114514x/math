import Suite.FranklV22YZB20CommonHinge
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace FranklV22YZB20UpperCrossing
open Real Set Filter
open FranklV22ShiftKernelJensen (kfun)
open FranklV22ShiftKernelTail (K' K_continuous K_derive)
open FranklV22YZB20CommonHinge (Crossing kfun_bitEntropy)
open FranklV10MaskedConstants (bitEntropy)

def levelSq (k t : ℝ) := Icc (0:ℝ) 1 ∩ (kfun k) ⁻¹' Ici (t^2)
def level (k t : ℝ) := {x : ℝ | x∈Icc (0:ℝ) 1 ∧ t^2≤kfun k (x*x)}
noncomputable def upperCrossing (k t : ℝ) := sSup (level k t)

theorem actual_upper_crossing {k t p : ℝ} (K : 0≤k) (T : 0<t)
    (P : p∈Icc (0:ℝ) 1) (L : t^2≤kfun k p) :
    Crossing k t (upperCrossing k t) := by
  have Good : IsCompact (levelSq k t) := isCompact_Icc.inter_right
    (isClosed_Ici.preimage (K_continuous k))
  obtain ⟨u,U,H⟩ := Good.exists_isMaxOn ⟨p,⟨P,L⟩⟩ continuousOn_id
  have N0 : kfun k 0<t^2 := by
    rw [FranklV22ShiftActualMinorant.kzero]
    exact sq_pos_of_pos T
  have N1 : kfun k 1<t^2 := by
    rw [kfun_bitEntropy]
    unfold bitEntropy FranklV10Coupling.entropyTerm
    simp
    linarith [sq_pos_of_pos T]
  have U0 : 0<u := lt_of_le_of_ne U.1.1 (fun Z=>not_lt_of_ge (Z ▸ U.2) N0)
  have U1 : u<1 := lt_of_le_of_ne U.1.2 (fun O=>not_lt_of_ge (O ▸ U.2) N1)
  have HU (v : ℝ) (V : v∈Icc 0 1) (B : t^2≤kfun k v) : v≤u := H ⟨V,B⟩
  have EQ : kfun k u=t^2 := by
    apply le_antisymm _ U.2
    by_contra! B
    obtain ⟨v,V,E⟩ := intermediate_value_Icc' U.1.2 (K_continuous k).continuousOn
      (show t^2∈Icc (kfun k 1) (kfun k u) from ⟨N1.le,B.le⟩)
    have I : v≤u := HU v ⟨U0.le.trans V.1,V.2⟩ E.ge
    have EE := le_antisymm I V.1
    rw [EE] at E
    linarith only [B,E]
  have slope : K' k u≤0 := by
    have M : IsMaxOn (kfun k) (Icc u 1) u := by
      intro v V
      change kfun k v≤kfun k u
      rcases V.1.eq_or_lt with E|E
      · rw [←E]
      · by_contra h
        have Q := lt_of_not_ge h
        exact not_le_of_gt E (HU v ⟨U0.le.trans V.1,V.2⟩ (by linarith only [Q,EQ]))
    have Tan : 1∈posTangentConeAt (Icc u 1) u := by
      apply one_mem_posTangentConeAt_iff_frequently.mpr
      apply Filter.Eventually.frequently
      have A : ∀ᶠ v : ℝ in nhdsWithin u (Ioi u), u<v := self_mem_nhdsWithin
      have B : ∀ᶠ v : ℝ in nhds u, v<1 := Iio_mem_nhds U1
      filter_upwards [A,B.filter_mono (show nhdsWithin u (Ioi u)≤nhds u from nhdsWithin_le_nhds)] with v A B
      exact ⟨A.le,B.le⟩
    have D := (hasDerivAt_iff_hasFDerivAt.mp (K_derive (k:=k) U0 U1)).hasFDerivWithinAt (s:=Icc u 1)
    simpa using M.localize.hasFDerivWithinAt_nonpos D Tan
  have Sq : √u*√u=u := by simpa only [pow_two] using sq_sqrt U0.le
  have R : √u<1 := by simpa only [sqrt_one] using sqrt_lt_sqrt U0.le U1
  have A0 : 0<√u := sqrt_pos.2 U0
  have D : IsGreatest (level k t) (√u) := by
    refine ⟨⟨⟨A0.le,R.le⟩,?_⟩,?_⟩
    · rw [Sq,EQ]
    · intro v V
      have S := HU (v*v) ⟨mul_nonneg V.1.1 V.1.1,by nlinarith [mul_nonneg V.1.1 (sub_nonneg.mpr V.1.2)]⟩ V.2
      calc
        v =√(v^2) := (sqrt_sq V.1.1).symm
        _ ≤ √u := sqrt_le_sqrt (by simpa only [pow_two] using S)
  rw [upperCrossing,D.csSup_eq]
  exact ⟨A0,R,by rw [Sq,EQ],by rwa [Sq]⟩

end FranklV22YZB20UpperCrossing
#print axioms FranklV22YZB20UpperCrossing.actual_upper_crossing

