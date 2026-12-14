import Suite.PrattResumeIteratesOriginalUniformScale

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

def prattActualRealInputDyad (primeOnly : Bool) (x : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n=>primeOnly=true→n.Prime)

theorem pratt_real_dyad_floor_bounds (x : ℝ) (hx : 0≤x) :
    2*⌊x⌋₊≤⌊2*x⌋₊ ∧ ⌊2*x⌋₊≤2*⌊x⌋₊+1 := by
  have X0 : 0≤2*x := by positivity
  have A := Nat.floor_le hx
  have B := Nat.lt_floor_add_one x
  have H : ((2*⌊x⌋₊:ℕ):ℝ)≤2*x := by
    push_cast
    linarith only [A]
  have K : (⌊2*x⌋₊:ℝ)<((2*⌊x⌋₊+2:ℕ):ℝ) := by
    have L := Nat.floor_le X0
    push_cast
    linarith only [B,L]
  have K' : ⌊2*x⌋₊<2*⌊x⌋₊+2 := by exact_mod_cast K
  exact ⟨(Nat.le_floor_iff X0).mpr H,by omega⟩

/-- Both true samples at a real x share the entire integer dyad
at floor x; there is at most one extra point, even when restricting
to prime points. -/
theorem pratt_real_dyad_nested_count (primeOnly : Bool) (x : ℝ) (hx : 0≤x) :
    prattLateInputDyad primeOnly ⌊x⌋₊⊆prattActualRealInputDyad primeOnly x ∧
    (prattActualRealInputDyad primeOnly x \ prattLateInputDyad primeOnly ⌊x⌋₊).card≤1 := by
  obtain ⟨lo,hi⟩ := pratt_real_dyad_floor_bounds x hx
  refine ⟨?_,?_⟩
  · intro n hn
    obtain ⟨hI,hP⟩:=Finset.mem_filter.mp hn
    obtain ⟨h1,h2⟩:=Finset.mem_Ioc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1,h2.trans lo⟩,hP⟩
  · have S : prattActualRealInputDyad primeOnly x \ prattLateInputDyad primeOnly ⌊x⌋₊
        ⊆ ({2*⌊x⌋₊+1}:Finset ℕ) := by
      intro n hn
      obtain ⟨hR,hInt⟩:=Finset.mem_sdiff.mp hn
      obtain ⟨hI,hP⟩:=Finset.mem_filter.mp hR
      obtain ⟨h1,h2⟩:=Finset.mem_Ioc.mp hI
      have H : ¬n≤2*⌊x⌋₊ := fun hr=>hInt (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1,hr⟩,hP⟩)
      exact Finset.mem_singleton.mpr (by omega)
    exact (Finset.card_le_card S).trans_eq (Finset.card_singleton _)

theorem pratt_loglog_floor_reference_drift (x : ℝ) (hx : 2≤x) :
    Real.log (Real.log (⌊x⌋₊:ℝ))≤Real.log (Real.log x) ∧
      Real.log (Real.log x)≤Real.log (Real.log (⌊x⌋₊:ℝ))+Real.log 2 := by
  let M := ⌊x⌋₊
  have hM := (Nat.le_floor_iff (by linarith : 0≤x)).mpr (show ((2:ℕ):ℝ)≤x by exact_mod_cast hx)
  have m2 : 2≤(M:ℝ) := by exact_mod_cast hM
  have m0 : 0<(M:ℝ) := by linarith
  have l0 := Real.log_pos (by linarith : 1<(M:ℝ))
  have A := Nat.floor_le (by linarith : 0≤x)
  have B := Nat.lt_floor_add_one x
  have C : x≤(M:ℝ)^2 := by
    change x<(M:ℝ)+1 at B
    nlinarith only [B,mul_nonneg (show 0≤(M:ℝ)-2 by linarith) m0.le,m2]
  have LL := Real.log_le_log m0 (show (M:ℝ)≤x from A)
  have LU := Real.log_le_log (by linarith : 0<x) C
  rw [Real.log_pow] at LU
  push_cast at LU
  refine ⟨Real.log_le_log l0 LL,?_⟩
  exact (Real.log_le_log (l0.trans_le LL) LU).trans_eq (by rw [Real.log_mul (by norm_num) l0.ne']; ring)

#print axioms pratt_real_dyad_floor_bounds
#print axioms pratt_real_dyad_nested_count
#print axioms pratt_loglog_floor_reference_drift
end
end Pratt
