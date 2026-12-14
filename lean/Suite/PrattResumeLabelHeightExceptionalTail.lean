import Suite.PrattResumeHeightDyadicMain
import Suite.PrattResumeLabelPrimeLogWindow
import Mathlib.Analysis.PSeries

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2900000

def prattLabelDyadIndex (q : ℕ) : ℕ := (q-1).log2

def prattLabelHeightBad (C : ℝ) (q : ℕ) : Prop :=
  q∈prattDyadicHeightExceptions (2^prattLabelDyadIndex q) C

theorem pratt_label_actual_dyad_index (q : ℕ) (hq : 1<q) :
    2^prattLabelDyadIndex q<q ∧ q≤2*(2^prattLabelDyadIndex q) := by
  have h0 : q-1≠0 := by omega
  have h₁ := Nat.log2_self_le h0
  have h₂ := Nat.lt_log2_self (n:=q-1)
  unfold prattLabelDyadIndex
  rw [pow_succ] at h₂
  omega

/-- A genuine absolute weighted tail of high-height exceptions: every
exception is tested against the original height at its unique dyad.
The chosen exponent 5 is enough for the source renewal error. -/
theorem pratt_label_large_height_exception_log_tail :
    ∃ C K : ℝ,1≤C ∧ 0<K ∧ ∃ J₀ : ℕ,1≤J₀ ∧
      ∀ J : ℕ,J₀≤J → ∀ S : Finset ℕ,
      (∀ q∈S,J≤prattLabelDyadIndex q ∧ prattLabelHeightBad C q) →
        (∑ q∈S,prattLabelPrimeLogWeight q)≤K/(J:ℝ)^5 := by
  obtain ⟨C,hC,HC⟩:=pratt_manuscript_dyadic_height_final 8 (by norm_num)
  obtain ⟨X₀,hX₀⟩:=eventually_atTop.mp HC
  let J₀ := max 1 X₀
  have hpow (j : ℕ) : j≤2^j := by
    induction j with
    | zero => simp
    | succ j IH =>
      rw [pow_succ]
      have H : 0<2^j := by positivity
      omega
  let A := 376/(Real.log 2)^7
  let Z (j : ℕ) : ℝ := 1/(j:ℝ)^2
  have hA : 0<A := by unfold A; positivity
  have hZ : Summable Z := by
    unfold Z
    simp_rw [←Real.rpow_natCast]
    exact Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hZ₀ (j : ℕ) : 0≤Z j := by unfold Z; positivity
  have hZp : 0<∑' j,Z j := by
    have H := hZ.sum_le_tsum {1} (fun j _=>hZ₀ j)
    have hOne : Z 1=1 := by norm_num [Z]
    have HH : Z 1≤∑' j,Z j := by simpa using H
    rw [hOne] at HH
    linarith
  refine ⟨C,A*(∑' j,Z j),hC,mul_pos hA hZp,J₀,le_max_left _ _,?_⟩
  intro J hJ S hS
  let F (j : ℕ) := S.filter (fun q=>prattLabelDyadIndex q=j)
  let I := S.image prattLabelDyadIndex
  have hJ₁ : 1≤J := (le_max_left _ _).trans hJ
  have hJp : (0:ℝ)<J := by exact_mod_cast hJ₁
  have hRows (j : ℕ) (hj : j∈I) :
      (∑ q∈F j,prattLabelPrimeLogWeight q)≤(A/(J:ℝ)^5)*Z j := by
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hj
    let j := prattLabelDyadIndex q
    let X := 2^j
    let l := Real.log 2
    have hjJ : J≤j := (hS q hq).1
    have hj0 : 0<j := hJ₁.trans hjJ
    have hjR : (0:ℝ)<j := by exact_mod_cast hj0
    have hXR : 0<(X:ℝ) := by unfold X; positivity
    have hl : 0<l := Real.log_pos (by norm_num)
    have hjX : X₀≤X := (le_max_right _ _).trans (hJ.trans (hjJ.trans (hpow j)))
    have hLog : Real.log (X:ℝ)=(j:ℝ)*l := by
      unfold X l; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have hSub : F j⊆prattDyadicHeightExceptions X C := by
      intro p hp
      obtain ⟨hpS,hpj⟩:=Finset.mem_filter.mp hp
      have H := (hS p hpS).2
      unfold prattLabelHeightBad at H
      rwa [hpj] at H
    have hC : ((F j).card:ℝ)≤(X:ℝ)*(188/Real.log (X:ℝ)^(8:ℝ)) :=
      (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (hX₀ X hjX)
    have hLoc (p : ℕ) (hp : p∈F j) :
        prattLabelPrimeLogWeight p≤(2*(j:ℝ)*l)/(X:ℝ) := by
      have ht := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hSub hp)).1)
      have hp₂ : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
      have hUp : (p:ℝ)≤2*(X:ℝ) := by exact_mod_cast ht.2
      have hLo : (X:ℝ)≤p := by exact_mod_cast (show X≤p by omega)
      have H := Real.log_le_log hp₂ hUp
      rw [Real.log_mul (by norm_num) hXR.ne',hLog] at H
      change Real.log (p:ℝ)≤l+(j:ℝ)*l at H
      have hJr : (1:ℝ)≤j := by exact_mod_cast hj0
      have H' : Real.log (p:ℝ)≤2*(j:ℝ)*l := by nlinarith only [H,mul_nonneg hl.le (show 0≤(j:ℝ)-1 by linarith)]
      exact (div_le_div_of_nonneg_right H' hp₂.le).trans
        (div_le_div_of_nonneg_left (by positivity) hXR hLo)
    have H : (∑ q∈F j,prattLabelPrimeLogWeight q)≤((F j).card:ℝ)*(2*(j:ℝ)*l/(X:ℝ)) := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hLoc
    refine H.trans ((mul_le_mul_of_nonneg_right hC (by positivity : 0≤2*(j:ℝ)*l/(X:ℝ))).trans ?_)
    rw [hLog]
    rw [show ((j:ℝ)*l)^(8:ℝ)=((j:ℝ)*l)^(8:ℕ) by simpa using Real.rpow_natCast ((j:ℝ)*l) 8]
    have Hz : (J:ℝ)^5≤(j:ℝ)^5 := pow_le_pow_left₀ hJp.le (by exact_mod_cast hjJ) _
    have HE : (X:ℝ)*(188/((j:ℝ)*l)^8)*(2*(j:ℝ)*l/(X:ℝ))=A/(j:ℝ)^7 := by
      unfold A
      change _=376/l^7/(j:ℝ)^7
      field_simp [hXR.ne',hjR.ne',hl.ne'] <;> ring
    rw [HE]
    unfold Z
    rw [show A/(j:ℝ)^7=(A/(j:ℝ)^5)*(1/(j:ℝ)^2) by field_simp [hjR.ne'] <;> ring_nf <;> simp]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hA.le (by positivity) Hz) (by positivity)
  rw [←Finset.sum_fiberwise_of_maps_to (fun q hq=>Finset.mem_image_of_mem prattLabelDyadIndex hq)]
  refine (Finset.sum_le_sum hRows).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hZ.sum_le_tsum I (fun j _=>hZ₀ j)) (by positivity)).trans_eq (by ring)

#print axioms pratt_label_large_height_exception_log_tail
end
end Pratt
