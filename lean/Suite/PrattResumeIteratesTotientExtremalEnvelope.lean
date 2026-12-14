import Suite.PrattResumeTotientEuler
import Suite.PrattResumeIteratesLcmBridge

namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattProfilePrimeCut (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 2 Y).filter Nat.Prime

def prattProfileEulerFactor (p : ℕ) : ℝ := 1+1/((p:ℝ)-1)

def prattProfileEulerProduct (Y : ℕ) : ℝ :=
  ∏ p∈prattProfilePrimeCut Y,prattProfileEulerFactor p

theorem prattProfileEulerFactor_ge_one (p : ℕ) (hp : 2≤p) : 1≤prattProfileEulerFactor p := by
  have P : (2:ℝ)≤p := by exact_mod_cast hp
  unfold prattProfileEulerFactor
  exact le_add_of_nonneg_right (one_div_nonneg.mpr (by linarith))

theorem prattProfileEulerFactor_anti {p q : ℕ} (hp : 2≤p) (hq : p≤q) :
    prattProfileEulerFactor q≤prattProfileEulerFactor p := by
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp
  have H : (p:ℝ)≤q := by exact_mod_cast hq
  unfold prattProfileEulerFactor
  exact add_le_add_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _

/-- For the actual count of distinct prime factors, replacing the
large prime factors by missing small ones can only increase m/φ(m).
No prime-distribution or extremizer assumption enters this step. -/
theorem pratt_profile_totient_upper_from_prime_count (m Y : ℕ) (hm : 0<m) (hY : 2≤Y)
    (cnt : m.primeFactors.card≤(prattProfilePrimeCut Y).card) :
    (m:ℝ)/(m.totient:ℝ)≤prattProfileEulerProduct Y := by
  let A := m.primeFactors
  let B := prattProfilePrimeCut Y
  let f := prattProfileEulerFactor
  have F0 (p : ℕ) (hp : p∈A) : 1≤f p :=
    prattProfileEulerFactor_ge_one _ (Nat.prime_of_mem_primeFactors hp).two_le
  have B2 (p : ℕ) (hp : p∈B) : 2≤p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  change A.card≤B.card at cnt
  have cnt' : (A \ B).card≤(B \ A).card := by
    have H1 := Finset.card_sdiff_add_card_inter A B
    have H2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at H2
    omega
  have topA : ∏ p∈A \ B,f p ≤ (f Y)^(A \ B).card := by
    have H : (∏ p∈A \ B,(f p))≤∏ _p∈A \ B,f Y := by
      apply Finset.prod_le_prod
      · intro p hp
        exact (by norm_num : (0:ℝ)≤1).trans (F0 p (Finset.mem_sdiff.mp hp).1)
      · intro p hp
        obtain ⟨hpA,hpB⟩:=Finset.mem_sdiff.mp hp
        have H : Y≤p := by
          by_contra! he
          have Q := Nat.prime_of_mem_primeFactors hpA
          exact hpB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Q.two_le,he.le⟩,Q⟩)
        exact prattProfileEulerFactor_anti hY H
    simpa only [Finset.prod_const] using H
  have Btop : (f Y)^(B \ A).card≤∏ p∈B \ A,f p := by
    have H : (∏ _p∈B \ A,f Y)≤∏ p∈B \ A,f p := by
      apply Finset.prod_le_prod
      · intro p _
        exact (by norm_num : (0:ℝ)≤1).trans (prattProfileEulerFactor_ge_one _ hY)
      · intro p hp
        have hB := (Finset.mem_sdiff.mp hp).1
        exact prattProfileEulerFactor_anti (B2 _ hB) (Finset.mem_Icc.mp (Finset.mem_filter.mp hB).1).2
    simpa only [Finset.prod_const] using H
  have HR := topA.trans ((pow_le_pow_right₀ (prattProfileEulerFactor_ge_one _ hY) cnt').trans Btop)
  have Hprod : (∏ p∈A,f p)≤∏ p∈B,f p := by
    have HiA : A∩B⊆A := Finset.inter_subset_left
    have HiB : A∩B⊆B := Finset.inter_subset_right
    rw [←Finset.prod_sdiff HiA,←Finset.prod_sdiff HiB]
    have eA : A \ (A∩B)=A \ B := by ext p; simp [and_not_self]
    have eB : B \ (A∩B)=B \ A := by ext p; simp [and_comm, and_not_self]
    rw [eA,eB]
    apply mul_le_mul_of_nonneg_right HR
    exact Finset.prod_nonneg (fun p hp=>(by norm_num : (0:ℝ)≤1).trans (F0 p (Finset.mem_inter.mp hp).1))
  rw [pratt_totient_ratio_euler m hm]
  exact Hprod

theorem pratt_profile_totient_lower_from_small_prime_coverage (m Y : ℕ) (hm : 0<m)
    (all : prattProfilePrimeCut Y⊆m.primeFactors) :
    prattProfileEulerProduct Y≤(m:ℝ)/(m.totient:ℝ) := by
  rw [pratt_totient_ratio_euler m hm]
  unfold prattProfileEulerProduct
  rw [←Finset.prod_sdiff all]
  have Z : 1≤∏ p∈m.primeFactors \ prattProfilePrimeCut Y,prattProfileEulerFactor p := by
    simpa using (Finset.prod_le_prod (f:=fun _ : ℕ=> (1:ℝ))
      (s:=m.primeFactors \ prattProfilePrimeCut Y) (fun _ _=>zero_le_one)
      (fun p hp=>prattProfileEulerFactor_ge_one _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le))
  have h0 : 0≤∏ p∈prattProfilePrimeCut Y,prattProfileEulerFactor p := by
    apply Finset.prod_nonneg
    intro p hp
    exact zero_le_one.trans (prattProfileEulerFactor_ge_one _ (Nat.prime_of_mem_primeFactors (all hp)).two_le)
  exact le_mul_of_one_le_left h0 Z

#print axioms pratt_profile_totient_upper_from_prime_count
#print axioms pratt_profile_totient_lower_from_small_prime_coverage
end
end Pratt
