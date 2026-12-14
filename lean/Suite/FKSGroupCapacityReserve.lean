import Suite.FKSGroupCapacityAssembleSingleton

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E] [Fintype E]

/-- Restore singleton edges at one physical vertex. The base samples
use at most B+1 slots, and at most B if the fractional slot was unused.
Only the exact unused-event probability is needed. -/
theorem conditional_singletons_from_fractional_reserve {J : Type} [Fintype J]
    (base : J→ℝ) (hn : ∀ i,0≤base i) (hbase : (∑ i,base i)=1)
    (unused : J→Prop) [DecidablePred unused]
    (B b : ℕ) (hBb : B≤b) (u : ℝ) (hu : 0≤u) (hu' : u≤1)
    (degree : J→ℕ) (hd : ∀ i,degree i≤B+1) (hdu : ∀ i,unused i→degree i≤B)
    (H0 : u=0 → ∀ i,unused i)
    (Hprob : 1-u≤∑ i,if unused i then base i else 0)
    (x : E→ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hX : (∑ e,x e)≤(b:ℝ)-((B:ℝ)+u)) :
    ∃ q : J→Finset E→ℝ,
      (∀ i m,0≤q i m) ∧ (∀ i,(∑ m,q i m)=1) ∧
      (∀ i m,0<q i m→degree i+m.card≤b) ∧
      ∀ e,(∑ i,base i*marginal (q i) e)=x e := by
  classical
  have Hx0 : 0≤∑ e,x e := Finset.sum_nonneg (fun e _ => (hx e).1)
  by_cases hb : B=b
  · have h0 : u=0 := by rw [hb] at hX; linarith only [hX,Hx0,hu]
    have hzero (e : E) : x e=0 := by
      have h1 := Finset.single_le_sum (f:=x) (fun j _ => (hx j).1) (Finset.mem_univ e)
      rw [hb,h0] at hX
      exact le_antisymm (by linarith only [h1,hX]) (hx e).1
    let q (_ : J) (m : Finset E) : ℝ := if m=∅ then 1 else 0
    refine ⟨q,?_,?_,?_,?_⟩
    · intro i m; by_cases H : m=∅ <;> simp [q,H]
    · intro i; simp [q]
    · intro i m hm
      by_cases H : m=∅
      · have HD := hdu i (H0 h0 i)
        simpa [H,hb] using HD
      · simp [q,H] at hm
    · intro e
      have Hm (i : J) : marginal (q i) e=0 := by
        unfold marginal
        apply Finset.sum_eq_zero
        intro m _
        by_cases H : m=∅ <;> simp [q,H]
      simp [Hm,hzero]
  · let p := ∑ i,if unused i then base i else 0
    let k := b-B-1
    have hp : 0≤p := Finset.sum_nonneg (fun i _ => by split <;> simp [hn])
    have hp' : p≤1 := by
      calc
        _ ≤ ∑ i,base i := Finset.sum_le_sum (fun i _ => by split <;> simp [hn])
        _ = 1 := hbase
    have hk : k+B+1=b := by omega
    have HK : (k:ℝ)+(B:ℝ)+1=b := by exact_mod_cast hk
    have HT : (∑ e,x e)≤(k:ℝ)+p := by
      change 1-u≤p at Hprob
      linarith only [HK,Hprob,hX]
    obtain ⟨lo,hi,Hlo,Hhi,Hm⟩ := singleton_two_level_laws x p k hx hp hp' HT
    let q (i : J) := if unused i then hi else lo
    refine ⟨q,?_,?_,?_,?_⟩
    · intro i m
      by_cases H : unused i <;> simp [q,H,Hlo.1,Hhi.1]
    · intro i
      by_cases H : unused i <;> simp [q,H,Hlo.2.1,Hhi.2.1]
    · intro i m hq
      by_cases H : unused i
      · have hq' : 0<hi m := by simpa [q,H] using hq
        have Hc := Hhi.2.2 _ hq'
        have Hd := hdu i H
        omega
      · have hq' : 0<lo m := by simpa [q,H] using hq
        have Hc := Hlo.2.2 _ hq'
        have Hd := hd i
        omega
    · intro e
      have Hterm (i : J) :
          base i*marginal (q i) e =
            (if unused i then base i else 0)*marginal hi e +
              (if unused i then 0 else base i)*marginal lo e := by
        by_cases H : unused i <;> simp [q,H]
      have Hcompl : (∑ i,if unused i then 0 else base i)=1-p := by
        have HS : p+(∑ i,if unused i then 0 else base i)=∑ i,base i := by
          unfold p
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          by_cases H : unused i <;> simp [H]
        linarith only [HS,hbase]
      simp_rw [Hterm,Finset.sum_add_distrib,← Finset.sum_mul]
      change p*marginal hi e+(∑ i,if unused i then 0 else base i)*marginal lo e=x e
      rw [Hcompl,add_comm]
      exact Hm e

#print axioms conditional_singletons_from_fractional_reserve
end
end FKS
