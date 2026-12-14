import Suite.PrattV40QuantitativeSplitTrace

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

def endpointMultiplicity (P : Finset ℕ) (M : ℕ) : ℕ :=
  ∏ p : P, if p.val ∣ M then p.val - 1 else 1

theorem endpointMultiplicity_mul_le (P : Finset ℕ) (hp : ∀ p : P, p.val.Prime)
    (M N : ℕ) :
    endpointMultiplicity P (M*N) ≤ endpointMultiplicity P M * endpointMultiplicity P N := by
  classical
  unfold endpointMultiplicity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p _
  have hpos : 1 ≤ p.val-1 := by have h := (hp p).two_le; omega
  by_cases hM : p.val ∣ M <;> by_cases hN : p.val ∣ N
  · simp only [if_pos hM, if_pos hN, if_pos (dvd_mul_of_dvd_left hM N)]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · simp [hM,hN, dvd_mul_of_dvd_left hM N]
  · simp [hM,hN, dvd_mul_of_dvd_right hN M]
  · simp [hM,hN,(hp p).dvd_mul]

/-- Actual §3 two-time cylinder weight for prescribed real prefix and
intervening products and offsets. This bounds any further restriction of
the cylinder in the smooth process, because restriction cannot increase mass. -/
theorem fixed_two_segment_cylinder_mass
    (P : Finset ℕ) (hp : ∀ p : P, p.val.Prime) (a : P → ℕ)
    (X : Finset (List ℕ × ((P → ℕ) × List (P → ℕ))))
    (j M N C D : ℕ) (hM : 0 < M) (hN : 0 < N)
    (hX : ∀ x ∈ X, NormalizedTrace P x.1 x.2.1 x.2.2 ∧
      x.2.2.head? = some a ∧ (∀ p : P, 0 < x.2.1 p ∧ x.2.1 p < p.val) ∧
      (∀ z ∈ x.2.2, ∀ p : P, ¬p.val ∣ z p) ∧
      (∀ m ∈ x.1, 2 ≤ m ∧ ∀ p, p.Prime → p ∣ m → p ∈ P) ∧
      j ≤ x.1.length ∧ Pratt.wordMultiplier (x.1.take j) = M ∧
      Pratt.wordMultiplier (x.1.drop j) = N ∧
      Pratt.wordOffset (x.1.take j) = C ∧ Pratt.wordOffset (x.1.drop j) = D) :
    (∑ x ∈ X, (1 : ℝ) / Pratt.wordMultiplier x.1) ≤
      ((endpointMultiplicity P M : ℝ) * endpointMultiplicity P N) / ((M : ℝ)*N) := by
  classical
  by_cases hE : X.Nonempty
  · obtain ⟨x0,hx0⟩ := hE
    let w := x0.1
    obtain ⟨hh₀, hh₁, hh₂, hh₃, hh₄, hh₅, hm₀, hn₀, hc₀, hd₀⟩ := hX x0 hx0
    have hword (x : List ℕ × ((P → ℕ) × List (P → ℕ))) (hx : x ∈ X) : x.1 = w := by
      obtain ⟨h1,_,_,h2,h3,h4,hm,hn,hc,hd⟩ := hX x hx
      exact normalized_smooth_trace_split_decode j h4 hh₅ h1 hh₀ h2 hh₃ h3 hh₄
        (hm.trans hm₀.symm) (hc.trans hc₀.symm) (hn.trans hn₀.symm) (hd.trans hd₀.symm)
    let Y := X.image Prod.snd
    have hm : Pratt.wordMultiplier w = M*N := by
      calc
        _ = Pratt.wordMultiplier (w.take j) * Pratt.wordMultiplier (w.drop j) := by
          simp only [Pratt.wordMultiplier, ← List.prod_append, List.take_append_drop]
        _ = _ := by rw [hm₀,hn₀]
    have hY : ∀ y ∈ Y, NormalizedTrace P w y.1 y.2 ∧ y.2.head? = some a ∧
        ∀ p : P, 0 < y.1 p ∧ y.1 p < p.val := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      have hh := hX x hx
      exact ⟨hword x hx ▸ hh.1, hh.2.1, hh.2.2.1⟩
    have hmass := normalized_trace_fixed_word_mass P w a Y hp (hm ▸ Nat.mul_pos hM hN) hY
    have hi : Set.InjOn Prod.snd (↑X : Set (List ℕ × ((P → ℕ) × List (P → ℕ)))) := by
      intro x hx y hy hxy
      exact Prod.ext ((hword x hx).trans (hword y hy).symm) hxy
    calc
      _ = ∑ y ∈ Y, (1 : ℝ) / Pratt.wordMultiplier w := by
        rw [show Y = X.image Prod.snd from rfl, Finset.sum_image (fun _ hx _ hy h => hi hx hy h)]
        exact Finset.sum_congr rfl (fun x hx => by rw [hword x hx])
      _ ≤ (endpointMultiplicity P (M*N) : ℝ) / ((M : ℝ)*N) := by
        simpa only [hm, endpointMultiplicity, Nat.cast_mul] using hmass
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast endpointMultiplicity_mul_le P hp M N)
        (by positivity)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hE
    simp only [he, Finset.sum_empty]
    positivity

#print axioms endpointMultiplicity_mul_le
#print axioms fixed_two_segment_cylinder_mass
end
end QuantitativePratt
