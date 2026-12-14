import Suite.PrattV14LinearFormSieve
import Mathlib.Algebra.BigOperators.Intervals

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem full_residue_period_sum {R : Type*} [AddCommMonoid R] (D q : ℕ) [NeZero D] (F : ZMod D→R) :
    (∑ i∈Finset.range D,F ((q+i:ℕ):ZMod D)) = ∑ a : ZMod D,F a := by
  have hFin (i : Fin D) : ZMod.finEquiv D i = ((i.val:ℕ):ZMod D) := by
    apply ZMod.val_injective D
    rw [ZMod.val_cast_of_lt i.isLt]
    cases D with
    | zero => exact Fin.elim0 i
    | succ d => rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv ((ZMod.finEquiv D).toEquiv.trans (Equiv.addLeft (q:ZMod D))) _ _
    (fun i => by simp [hFin,Nat.cast_add])

theorem short_interval_residue_injective (D q r : ℕ) [NeZero D] (hR : r≤D) :
    Set.InjOn (fun i : ℕ => ((q+i:ℕ):ZMod D)) (↑(Finset.range r) : Set ℕ) := by
  intro i hi j hj heq
  have hI := Finset.mem_range.mp (show i∈Finset.range r from hi)
  have hJ := Finset.mem_range.mp (show j∈Finset.range r from hj)
  have H (u v : ℕ) (hu : u<r) (hv : v<r) (huv : u<v)
      (H : ((q+u:ℕ):ZMod D)=((q+v:ℕ):ZMod D)) : False := by
    have hdiv := (Nat.modEq_iff_dvd' (show q+u≤q+v by omega)).mp ((ZMod.eq_iff_modEq_nat D).mp H)
    have H' : q+v-(q+u)=v-u := by omega
    rw [H'] at hdiv
    have hd := Nat.le_of_dvd (show 0<v-u by omega) hdiv
    omega
  by_contra H'
  rcases lt_or_gt_of_ne H' with h | h
  · exact H i j hI hJ h heq
  · exact H j i hJ hI h heq.symm

theorem residue_set_short_interval_bound (D q r : ℕ) [NeZero D] (hR : r≤D)
    (S : Finset (ZMod D)) :
    ((Finset.range r).filter (fun i => ((q+i:ℕ):ZMod D)∈S)).card≤S.card := by
  let U := (Finset.range r).filter (fun i => ((q+i:ℕ):ZMod D)∈S)
  let f (i : ℕ) : ZMod D := (q+i:ℕ)
  have hSub : U.image f⊆S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2
  have hI : Set.InjOn f (↑U : Set ℕ) := fun i hi j hj h =>
    short_interval_residue_injective D q r hR (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h
  have H := Finset.card_le_card hSub
  rwa [Finset.card_image_of_injOn hI] at H

/-- Endpoint estimate for an actual allowed/forbidden residue set in an
    arbitrary integer interval: absolute counting error at most its
    cardinality. This gives precisely O(k^ω(D)) after the CRT count. -/
theorem residue_set_interval_endpoint_bound (D q N : ℕ) [NeZero D] (S : Finset (ZMod D)) :
    |(((Finset.range N).filter (fun i=>((q+i:ℕ):ZMod D)∈S)).card:ℝ) -
      (N:ℝ)*(S.card:ℝ)/(D:ℝ)| ≤ S.card := by
  let f (u : ZMod D) : ℕ := if u∈S then 1 else 0
  have hf : (∑ a : ZMod D,f a)=S.card := by
    simp [f,Finset.sum_boole]
  have hPeriod (j : ℕ) :
      (∑ i∈Finset.range (D*j),f ((q+i:ℕ):ZMod D))=j*S.card := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Nat.mul_succ,Finset.sum_range_add,ih,Nat.succ_mul]
        congr 1
        calc
          _ = ∑ i∈Finset.range D,f (((q+D*j)+i:ℕ):ZMod D) := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [Nat.add_assoc]
          _ = _ := (full_residue_period_sum D (q+D*j) f).trans hf
  let j := N/D
  let r := N%D
  let R := ((Finset.range r).filter (fun i=>((q+D*j+i:ℕ):ZMod D)∈S)).card
  have hN : D*j+r=N := Nat.div_add_mod N D
  have hr : r<D := Nat.mod_lt N (Nat.pos_of_ne_zero (NeZero.ne D))
  have Hcount : ((Finset.range N).filter (fun i=>((q+i:ℕ):ZMod D)∈S)).card=j*S.card+R := by
    calc
      _ = ∑ i∈Finset.range N,f ((q+i:ℕ):ZMod D) := by simp [f,Finset.sum_boole]
      _ = _ := by
        rw [← hN,Finset.sum_range_add,hPeriod]
        congr 1
        simp [R,f,Finset.sum_boole,Nat.add_assoc]
  rw [Hcount,Nat.cast_add,Nat.cast_mul]
  have hCN : (N:ℝ)=(D:ℝ)*(j:ℝ)+(r:ℝ) := by exact_mod_cast hN.symm
  rw [hCN]
  have hd : (0:ℝ)<D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have Herror : ((j:ℝ)*(S.card:ℝ)+(R:ℝ)) -
      ((D:ℝ)*(j:ℝ)+(r:ℝ))*(S.card:ℝ)/(D:ℝ) =
        (R:ℝ)-(r:ℝ)*(S.card:ℝ)/(D:ℝ) := by field_simp [hd.ne']; ring
  rw [Herror]
  have hRupper : (R:ℝ)≤S.card := by
    exact_mod_cast residue_set_short_interval_bound D (q+D*j) r hr.le S
  have hRem : ((r:ℝ)*(S.card:ℝ)/(D:ℝ))≤S.card := by
    apply (div_le_iff₀ hd).mpr
    rw [mul_comm (S.card:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hr.le
  apply abs_le.mpr
  constructor <;> linarith only [hRupper,hRem,show (0:ℝ)≤R by positivity,
    show 0≤(r:ℝ)*(S.card:ℝ)/(D:ℝ) by positivity]

#print axioms residue_set_interval_endpoint_bound
end
end Pratt
