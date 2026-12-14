import Suite.PrattV14LabelCost
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Divisors

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def prattLabelPairDivisor (u v : ℕ) : ℕ := if u=v then u else u*v

def prattLabelSquareWeight (P : Finset ℕ) (F : ℕ→ℝ) (d : ℕ) : ℝ :=
  ∑ z∈((P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2=d)),F z.1*F z.2

theorem pratt_label_pair_divisor_test (p u v : ℕ) (hp : p.Prime) (hu : u.Prime) (hv : v.Prime) :
    prattLabelPairDivisor u v ∣ p-1 ↔ u∈children p ∧ v∈children p := by
  unfold prattLabelPairDivisor children
  have hN : p-1≠0 := by have H:=hp.two_le; omega
  by_cases H : u=v
  · subst v
    simp [Nat.mem_primeFactors,hu,hN]
  · rw [if_neg H]
    constructor
    · intro HH
      exact ⟨Nat.mem_primeFactors.mpr ⟨hu,(dvd_mul_right u v).trans HH,hN⟩,
        Nat.mem_primeFactors.mpr ⟨hv,(dvd_mul_left v u).trans HH,hN⟩⟩
    · intro HH
      exact ((Nat.coprime_primes hu hv).mpr H).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors HH.1) (Nat.dvd_of_mem_primeFactors HH.2)

/-- Exact finite square test for the bootstrap arithmetic. The cutoff
    D drops precisely those diagonal primes or distinct-prime products
    whose divisor exceeds D, not a different pair-count model. -/
theorem pratt_label_square_divisor_test (p D : ℕ) (hp : p.Prime) (F : ℕ→ℝ)
    (P : Finset ℕ) (hP : ∀ q∈P,q.Prime) (hSup : children p⊆P) :
    (∑ d∈((p-1).divisors.filter fun d=>d≤D),prattLabelSquareWeight P F d) =
      ∑ z∈((children p×ˢchildren p).filter
          (fun z=>prattLabelPairDivisor z.1 z.2≤D)),F z.1*F z.2 := by
  classical
  let U := (children p×ˢchildren p).filter (fun z=>prattLabelPairDivisor z.1 z.2≤D)
  let V := (p-1).divisors.filter fun d=>d≤D
  let f (z : ℕ×ℕ) := prattLabelPairDivisor z.1 z.2
  have hN : p-1≠0 := by have H := hp.two_le; omega
  have hMaps : ∀ z∈U,f z∈V := by
    intro z hz
    obtain ⟨hz',H⟩:=Finset.mem_filter.mp hz
    obtain ⟨hu,hv⟩:=Finset.mem_product.mp hz'
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(pratt_label_pair_divisor_test p z.1 z.2 hp (child_prime hu) (child_prime hv)).mpr ⟨hu,hv⟩,hN⟩,H⟩
  change (∑ d∈V,prattLabelSquareWeight P F d) = ∑ z∈U,_
  rw [←Finset.sum_fiberwise_of_maps_to hMaps]
  apply Finset.sum_congr rfl
  intro d hd
  have EH : ((P×ˢP).filter (fun z=>f z=d))=U.filter (fun z=>f z=d) := by
    ext z
    have HD := Finset.mem_filter.mp hd
    constructor
    · intro hz
      obtain ⟨hpq,H⟩:=Finset.mem_filter.mp hz
      obtain ⟨h₁,h₂⟩:=Finset.mem_product.mp hpq
      have Hdiv : f z∣p-1 := H ▸ (Nat.mem_divisors.mp HD.1).1
      have HH := (pratt_label_pair_divisor_test p z.1 z.2 hp (hP _ h₁) (hP _ h₂)).mp Hdiv
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr HH,by change f z≤D; rw [H]; exact HD.2⟩,H⟩
    · intro hz
      obtain ⟨hZ,H⟩:=Finset.mem_filter.mp hz
      obtain ⟨h₁,h₂⟩:=Finset.mem_product.mp (Finset.mem_filter.mp hZ).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hSup h₁,hSup h₂⟩,H⟩
  unfold prattLabelSquareWeight
  exact congrArg (fun S : Finset (ℕ×ℕ)=>∑ z∈S,F z.1*F z.2) EH

theorem pratt_label_square_full (p : ℕ) (hp : p.Prime) (F : ℕ→ℝ)
    (P : Finset ℕ) (hP : ∀ q∈P,q.Prime) (hSup : children p⊆P) :
    ∑ d∈(p-1).divisors,prattLabelSquareWeight P F d =
      (∑ q∈children p,F q)^2 := by
  have hN : 0<p-1 := by have H:=hp.two_le; omega
  have H := pratt_label_square_divisor_test p (p-1) hp F P hP hSup
  have E₁ : (p-1).divisors.filter (fun d=>d≤p-1)=(p-1).divisors := by
    ext d
    simp only [Finset.mem_filter]
    exact ⟨And.left,fun h=>⟨h,Nat.le_of_dvd hN (Nat.mem_divisors.mp h).1⟩⟩
  have E₂ : ((children p×ˢchildren p).filter (fun z=>prattLabelPairDivisor z.1 z.2≤p-1))=
      (children p×ˢchildren p) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_product]
    exact ⟨And.left,fun H=>⟨H,Nat.le_of_dvd hN
      ((pratt_label_pair_divisor_test p z.1 z.2 hp (child_prime H.1) (child_prime H.2)).mpr H)⟩⟩
  rw [E₁,E₂,Finset.sum_product] at H
  rw [H,pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mul_sum]

#print axioms pratt_label_square_divisor_test
#print axioms pratt_label_square_full
end
end Pratt
