import Suite.FranklV22YZSecondTierWholeRows
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
namespace FranklV22YZAdaptiveSecondTier
open scoped BigOperators
open Set Real FranklV22ShiftRatEntropy
open FranklV22YZClosedRateCell FranklV22YZSecondTierBreakpoints
open FranklV22YZSecondTierWholeRows FranklV22YZSecondTierPlaneSigns

def scale : ℚ := 1000000000000
def sqrtN (q : ℚ) : ℕ := Nat.sqrt ⌊q*scale^2⌋₊
def sqrtL (q : ℚ) : ℚ := (sqrtN q:ℚ)/scale
def sqrtU (q : ℚ) : ℚ := ((sqrtN q:ℚ)+1)/scale
def makeCell (l r : ℚ) : Cell :=
  ⟨l,r,
    sqrtL ((2*r*Hlo r-Hhi (r^2))/r^2),
    if l=0 then 1 else sqrtU ((2*l*Hhi l-Hlo (l^2))/l^2),
    sqrtL (hlo (l^2) (r^2)),sqrtU (hhi (l^2) (r^2)),
    sqrtL ((1-r)*hlo l r),sqrtU ((1-l)*hhi l r)⟩
def certify (l r : ℚ) (c : Coeff) : Bool :=
  let v := makeCell l r
  decide (v.Valid ∧ (0.00000040:ℚ)<boundScore v c)
def verifyBand : Nat→ℚ→ℚ→Coeff→Bool
  | 0,l,r,c => certify l r c
  | n+1,l,r,c =>
      if certify l r c then true else
        verifyBand n l ((l+r)/2) c && verifyBand n ((l+r)/2) r c
theorem certificate_sound (l r : ℚ) (c : Coeff) (h : certify l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (0.00000040:ℝ) < actualScore c x := by
  unfold certify at h
  obtain ⟨hv,hm⟩ := of_decide_eq_true h
  have H := bound_real (makeCell l r) c hv x hl hr
  have Z : ((0.00000040:ℚ):ℝ) < (boundScore (makeCell l r) c:ℝ) := Rat.cast_lt.mpr hm
  push_cast at Z
  exact Z.trans_le H
theorem verify_band_sound (fuel : Nat) (l r : ℚ) (c : Coeff) (h : verifyBand fuel l r c=true)
    (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (0.00000040:ℝ) < actualScore c x := by
  induction fuel generalizing l r with
  | zero => exact certificate_sound l r c h x hl hr
  | succ n ih =>
    rw [verifyBand] at h
    split at h
    · rename_i hC
      exact certificate_sound l r c hC x hl hr
    · have hh : verifyBand n l ((l+r)/2) c=true ∧ verifyBand n ((l+r)/2) r c=true := by
        simpa only [Bool.and_eq_true] using h
      by_cases H : x≤((((l+r)/2):ℚ):ℝ)
      · exact ih l ((l+r)/2) hh.1 hl H
      · exact ih ((l+r)/2) r hh.2 (le_of_not_ge H) hr

def rowSorted (p : Plane) : List ℚ :=
  (rowCuts p).eraseDups.mergeSort (fun a b => decide (a≤b))
def rowBands (p : Plane) : List (ℚ×ℚ) := (rowSorted p).zip (rowSorted p).tail
def allBandCertificates (fuel : Nat) (p : Plane) : Bool :=
  (rowBands p).all (fun (l,r) => verifyBand fuel l r (coefficients p ((l+r)/2)))
theorem actual_row_band (fuel : Nat) (p : Plane) (hc : allBandCertificates fuel p=true)
    (l r : ℚ) (hb : (l,r)∈rowBands p) (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (0.00000040:ℝ) < actualScore (coefficients p ((l+r)/2)) x := by
  have H := List.all_eq_true.mp hc (l,r) hb
  exact verify_band_sound fuel l r _ H x hl hr
def geometry (p : Plane) : Prop :=
    rowSorted p = 0::(rowSorted p).tail ∧ (rowSorted p).tail.getLastD 0=1 ∧
    (rowBands p).all (fun a => decide (a.1<a.2) &&
      (rowCuts p).all (fun t => decide (t≤a.1 ∨ a.2≤t)))=true
instance (p : Plane) : Decidable (geometry p) := by unfold geometry; infer_instance
theorem original_geometry : officialPackedRows.all (fun p => decide (geometry p))=true := by native_decide
private theorem locateZip (l : List ℚ) (a : ℚ) (x : ℝ) (hl : (a:ℝ)≤x)
    (hr : x<((l.getLastD a : ℚ):ℝ)) :
    ∃ c∈(a::l).zip l, (c.1:ℝ)≤x ∧ x≤(c.2:ℝ) := by
  induction l generalizing a with
  | nil => simp at hr; exact (not_lt_of_ge hl hr).elim
  | cons b l ih =>
    by_cases H : x ≤ (b:ℝ)
    · exact ⟨(a,b),by simp,hl,H⟩
    · obtain ⟨c,hc,hc1,hc2⟩ := ih b (le_of_not_ge H) (by simpa only [List.getLastD_cons] using hr)
      exact ⟨c,by simp [hc],hc1,hc2⟩
theorem entire_source_plane (fuel : Nat) (p : Plane) (hp : p∈officialPackedRows)
    (hcert : allBandCertificates fuel p=true) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    (∃ t∈rowCuts p, (t:ℝ)=x ∧ (0.00000040:ℝ)<actualScore (coefficients p t) x) ∨
    (∃ l r : ℚ, (l,r)∈rowBands p ∧ (l:ℝ)≤x ∧ x≤(r:ℝ) ∧
      (0.00000040:ℝ)<actualScore (coefficients p ((l+r)/2)) x ∧
      ∀ t∈rowCuts p, ((t:ℝ)<x ↔ t<(l+r)/2) ∧ ((t:ℝ)≤x ↔ t≤(l+r)/2)) := by
  classical
  by_cases H : ∃ t∈rowCuts p, (t:ℝ)=x
  · obtain ⟨t,ht,ht'⟩ := H
    exact Or.inl ⟨t,ht,ht',ht' ▸ actual_breakpoint_margin p hp t ht⟩
  apply Or.inr
  have hx1 : x < 1 := by
    apply lt_of_le_of_ne hx.2
    intro E
    apply H
    exact ⟨1,by simp [rowCuts],by simpa only [Rat.cast_one] using E.symm⟩
  obtain ⟨G0,G1,G2⟩ := of_decide_eq_true (List.all_eq_true.mp original_geometry p hp)
  change rowSorted p = 0::(rowSorted p).tail at G0
  change (rowSorted p).tail.getLastD 0=1 at G1
  rw [show rowBands p = (0::(rowSorted p).tail).zip (rowSorted p).tail by
    unfold rowBands; rw [← G0] ] at G2
  obtain ⟨⟨l,r⟩,hb,hl,hr⟩ := locateZip (rowSorted p).tail 0 x (by exact_mod_cast hx.1)
    (by rw [G1]; exact_mod_cast hx1)
  have hb' : (l,r)∈rowBands p := by unfold rowBands; rw [←G0] at hb; exact hb
  have hM := actual_row_band fuel p hcert l r hb' x hl hr
  have Gr := List.all_eq_true.mp G2 (l,r) hb
  simp only [Bool.and_eq_true] at Gr
  have hLR : l<r := of_decide_eq_true Gr.1
  have hLM : l<(l+r)/2 := by linarith
  have hMR : (l+r)/2<r := by linarith
  refine ⟨l,r,hb',hl,hr,hM,?_⟩
  intro t ht
  have hT : x≠(t:ℝ) := fun E => H ⟨t,ht,E.symm⟩
  have hh : t≤l ∨ r≤t := of_decide_eq_true (List.all_eq_true.mp Gr.2 t ht)
  rcases hh with hh|hh
  · have T := lt_of_le_of_ne ((Rat.cast_le.mpr hh).trans hl) (Ne.symm hT)
    have M := hh.trans_lt hLM
    simp [T,T.le,M,M.le]
  · have T := lt_of_le_of_ne (hr.trans (Rat.cast_le.mpr hh)) hT
    have M := hMR.trans_le hh
    simp [not_lt_of_ge T.le,not_le_of_gt T,not_lt_of_ge M.le,not_le_of_gt M]
theorem entire_source_plane_from_bands (p : Plane) (hp : p∈officialPackedRows)
    (hband : ∀ l r : ℚ, (l,r)∈rowBands p → ∀ x : ℝ, (l:ℝ)≤x → x≤(r:ℝ) →
      (0.00000040:ℝ)<actualScore (coefficients p ((l+r)/2)) x) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    (∃ t∈rowCuts p, (t:ℝ)=x ∧ (0.00000040:ℝ)<actualScore (coefficients p t) x) ∨
    (∃ l r : ℚ, (l,r)∈rowBands p ∧ (l:ℝ)≤x ∧ x≤(r:ℝ) ∧
      (0.00000040:ℝ)<actualScore (coefficients p ((l+r)/2)) x ∧
      ∀ t∈rowCuts p, ((t:ℝ)<x ↔ t<(l+r)/2) ∧ ((t:ℝ)≤x ↔ t≤(l+r)/2)) := by
  classical
  by_cases H : ∃ t∈rowCuts p, (t:ℝ)=x
  · obtain ⟨t,ht,ht'⟩ := H
    exact Or.inl ⟨t,ht,ht',ht' ▸ actual_breakpoint_margin p hp t ht⟩
  apply Or.inr
  have hx1 : x < 1 := by
    apply lt_of_le_of_ne hx.2
    intro E
    apply H
    exact ⟨1,by simp [rowCuts],by simpa only [Rat.cast_one] using E.symm⟩
  obtain ⟨G0,G1,G2⟩ := of_decide_eq_true (List.all_eq_true.mp original_geometry p hp)
  change rowSorted p = 0::(rowSorted p).tail at G0
  change (rowSorted p).tail.getLastD 0=1 at G1
  rw [show rowBands p = (0::(rowSorted p).tail).zip (rowSorted p).tail by
    unfold rowBands; rw [← G0] ] at G2
  obtain ⟨⟨l,r⟩,hb,hl,hr⟩ := locateZip (rowSorted p).tail 0 x (by exact_mod_cast hx.1)
    (by rw [G1]; exact_mod_cast hx1)
  have hb' : (l,r)∈rowBands p := by unfold rowBands; rw [←G0] at hb; exact hb
  have hM := hband l r hb' x hl hr
  have Gr := List.all_eq_true.mp G2 (l,r) hb
  simp only [Bool.and_eq_true] at Gr
  have hLR : l<r := of_decide_eq_true Gr.1
  have hLM : l<(l+r)/2 := by linarith
  have hMR : (l+r)/2<r := by linarith
  refine ⟨l,r,hb',hl,hr,hM,?_⟩
  intro t ht
  have hT : x≠(t:ℝ) := fun E => H ⟨t,ht,E.symm⟩
  have hh : t≤l ∨ r≤t := of_decide_eq_true (List.all_eq_true.mp Gr.2 t ht)
  rcases hh with hh|hh
  · have T := lt_of_le_of_ne ((Rat.cast_le.mpr hh).trans hl) (Ne.symm hT)
    have M := hh.trans_lt hLM
    simp [T,T.le,M,M.le]
  · have T := lt_of_le_of_ne (hr.trans (Rat.cast_le.mpr hh)) hT
    have M := hMR.trans_le hh
    simp [not_lt_of_ge T.le,not_le_of_gt T,not_lt_of_ge M.le,not_le_of_gt M]

end FranklV22YZAdaptiveSecondTier
#print axioms FranklV22YZAdaptiveSecondTier.actual_row_band
#print axioms FranklV22YZAdaptiveSecondTier.entire_source_plane
