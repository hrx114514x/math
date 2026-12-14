import Suite.FranklV10MaskedSubsetEntropy

namespace FranklV10ShiftMarkers
open Finset
noncomputable section

def bump (c p : ℝ) := (c-p)/(1-p)

theorem bump_valid {c p : ℝ} (hc : c<1) (hp : 0≤p) (hpc : p≤c) :
    0≤bump c p ∧ bump c p≤c ∧ p+(1-p)*bump c p=c := by
  have h₁ : 0<1-p := sub_pos.mpr (hpc.trans_lt hc)
  unfold bump
  refine ⟨div_nonneg (sub_nonneg.mpr hpc) h₁.le,?_,?_⟩
  · apply (div_le_iff₀ h₁).mpr
    nlinarith [mul_nonneg hp (sub_pos.mpr hc).le]
  · field_simp

/-- Exact regularization slack for the mixture used in SHIFT §1. -/
theorem regularize_slack {c p q k : ℝ} (hc : 0≤c) (hp : 0≤p) (hpc : p≤c)
    (hq : 0≤q) (hq' : q≤1) (hk : 1≤k) :
    let p' := (1-1/k)*p+(c/(2*k))*q
    0≤p' ∧ p'≤c-c/(2*k) := by
  dsimp only
  have hk₀ : 0<k := zero_lt_one.trans_le hk
  have hmul : 0≤1-1/k := sub_nonneg.mpr ((div_le_one hk₀).mpr hk)
  have hcdiv : 0≤c/(2*k) := div_nonneg hc (mul_nonneg (by norm_num) hk₀.le)
  refine ⟨add_nonneg (mul_nonneg hmul hp) (mul_nonneg hcdiv hq),?_⟩
  calc
    _ ≤ (1-1/k)*c+(c/(2*k))*1 :=
      add_le_add (mul_le_mul_of_nonneg_left hpc hmul) (mul_le_mul_of_nonneg_left hq' hcdiv)
    _ = _ := by field_simp [hk₀.ne'] <;> ring

theorem bump_lower_from_slack {c p δ : ℝ} (hc : c<1) (hp : 0≤p) (hδ : 0≤δ) (hslack : p≤c-δ) :
    δ≤bump c p := by
  have hp' : p≤c := hslack.trans (sub_le_self _ hδ)
  apply (le_div_iff₀ (sub_pos.mpr (hp'.trans_lt hc))).mpr
  nlinarith [mul_nonneg hp hδ]

/-- Marker-state masses for the genuine two-marker alphabet. -/
def markerWeight (b δ : ℝ) : Bool×Bool→ℝ
  | (true,true) => δ
  | (true,false) => b-δ
  | (false,true) => b-δ
  | (false,false) => 1-2*b+δ

theorem marker_weight_lower {b δ : ℝ} (hδ : 2*δ≤b) (hb : 2*b≤1) (m : Bool×Bool) :
    δ≤markerWeight b δ m := by
  rcases m with ⟨u,v⟩
  cases u <;> cases v <;> simp only [markerWeight] <;> linarith

theorem marker_weight_total (b δ : ℝ) :
    ∑ m : Bool×Bool,markerWeight b δ m=1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,markerWeight]
  ring

theorem marker_left_mass (b δ : ℝ) :
    (∑ v : Bool,markerWeight b δ (true,v))=b := by
  rw [Fintype.sum_bool]
  unfold markerWeight
  ring

theorem marker_right_mass (b δ : ℝ) :
    (∑ u : Bool,markerWeight b δ (u,true))=b := by
  rw [Fintype.sum_bool]
  unfold markerWeight
  ring

def markBit (x : Bool) (m : Bool×Bool) := (x || m.1,x || m.2)

theorem marker_exact_recovery (x : Bool) (m : Bool×Bool) (hm : m≠(true,true)) :
    ((markBit x m).1 && (markBit x m).2) = x := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> cases x <;> simp_all [markBit]

theorem marker_or_union (x y : Bool) (m l : Bool×Bool) :
    markBit (x || y) (m.1 || l.1,m.2 || l.2) =
      ((markBit x m).1 || (markBit y l).1,(markBit x m).2 || (markBit y l).2) := by
  rcases m with ⟨a,b⟩
  rcases l with ⟨c,d⟩
  cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

end
end FranklV10ShiftMarkers
#print axioms FranklV10ShiftMarkers.bump_valid
#print axioms FranklV10ShiftMarkers.regularize_slack
#print axioms FranklV10ShiftMarkers.marker_weight_lower
#print axioms FranklV10ShiftMarkers.marker_exact_recovery
