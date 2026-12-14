import Suite.FKSGroupGainOneSide
import Suite.FKSSamplingTolerantAssignment
import Suite.FKSPartitionUniform

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s : Finset E} {τ σ ℓ : ℝ}

def TolerantSamplingDraw.gainAllTieChoices (A : TolerantSamplingDraw ed h s τ σ ℓ) :
    Finset (E→Option V) := Fintype.piFinset (fun f => tieChoices ed (A.shortest f))

theorem TolerantSamplingDraw.gainAllTieChoices_nonempty (A : TolerantSamplingDraw ed h s τ σ ℓ) :
    A.gainAllTieChoices.Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ => ⟨none,by simp [tieChoices]⟩

def TolerantSamplingDraw.gainOrdinaryTupleFee (A : TolerantSamplingDraw ed h s τ σ ℓ)
    (e : E) (d : Option V) : ℝ :=
  if A.isStrict e ∨ (A.isTied e ∧ tieGroup ed (A.shortest (A.pivot e)) e=d)
  then 0 else 1/3+linearSurcharge ed e

theorem TolerantSamplingDraw.gainTupleFee_eq_ordinary
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) (c : E→Option V) :
    A.gainOrdinaryTupleFee e (c (A.pivot e))=gainRobustOrdinary ed (A.kept c) e := by
  unfold TolerantSamplingDraw.gainOrdinaryTupleFee gainRobustOrdinary TolerantSamplingDraw.kept
  split <;> simp_all

theorem TolerantSamplingDraw.gain_tied_fee_exact
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) (ht : A.isTied e) :
    (∑ c∈A.gainAllTieChoices,gainRobustOrdinary ed (A.kept c) e)/
      (A.gainAllTieChoices.card:ℝ) =
        (1/3+linearSurcharge ed e)*
          (((ed (A.shortest (A.pivot e))).card:ℝ)/((ed (A.shortest (A.pivot e))).card+1)) := by
  classical
  simp_rw [← A.gainTupleFee_eq_ordinary e]
  rw [show (∑ c∈A.gainAllTieChoices,A.gainOrdinaryTupleFee e (c (A.pivot e)))/
      (A.gainAllTieChoices.card:ℝ) =
      (∑ d∈tieChoices ed (A.shortest (A.pivot e)),A.gainOrdinaryTupleFee e d)/
        ((tieChoices ed (A.shortest (A.pivot e))).card:ℝ) from
    uniform_pi_mean_eval _ (fun _ => ⟨none,by simp [tieChoices]⟩) _ _]
  let f := A.pivot e
  let cs := tieChoices ed (A.shortest f)
  let d := tieGroup ed (A.shortest f) e
  let fee := 1/3+linearSurcharge ed e
  have hd : d∈cs := tieGroup_mem_choices ed _ e
  have hNS : ¬A.isStrict e := fun hs => not_lt_of_ge ht.2.1 hs.2
  have hsum : (∑ b∈cs,A.gainOrdinaryTupleFee e b)=((cs.erase d).card:ℝ)*fee := by
    rw [← Finset.sum_erase_add _ _ hd]
    have H0 : A.gainOrdinaryTupleFee e d=0 := by
      simp [TolerantSamplingDraw.gainOrdinaryTupleFee,d,f,ht,hNS]
    rw [H0,add_zero]
    calc
      _ = ∑ b∈cs.erase d,fee := by
        apply Finset.sum_congr rfl
        intro b hb
        have HH := (Finset.mem_erase.mp hb).1.symm
        simpa [TolerantSamplingDraw.gainOrdinaryTupleFee,ht,hNS,fee] using
          (if_neg HH : (if d=b then (0:ℝ) else fee)=fee)
      _ = _ := by simp [nsmul_eq_mul]
  have He : (cs.erase d).card=(ed (A.shortest f)).card := by
    rw [Finset.card_erase_of_mem hd]
    simp [cs,tieChoices_card]
  change (∑ b∈cs,A.gainOrdinaryTupleFee e b)/(cs.card:ℝ)=_
  rw [hsum,He,show cs.card=(ed (A.shortest f)).card+1 from tieChoices_card ed _]
  push_cast
  ring

/-- Actual average of the robust tied client fee, over the uniform
choice of all retained clique labels, satisfies the strict 13/28 cap. -/
theorem TolerantSamplingDraw.gain_tied_fee_cap
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E)
    (ht : A.isTied e) (hmin : 2≤(ed e).card) :
    (∑ c∈A.gainAllTieChoices,gainRobustOrdinary ed (A.kept c) e)/
      (A.gainAllTieChoices.card:ℝ)≤13/28 := by
  rw [A.gain_tied_fee_exact e ht]
  let f := A.pivot e
  let j := (ed (A.shortest f)).card
  let i := (ed e).card
  have he : e∈A.ties f := Finset.mem_filter.mpr ⟨ht.1.1,rfl,ht⟩
  have H : j ≤ i := (A.shortest_spec f e he).2
  have Hj : (j:ℝ) ≤ i := by exact_mod_cast H
  have Hi : (2:ℝ)≤ i := by exact_mod_cast hmin
  have Hrat : (j:ℝ)/(j+1)≤(i:ℝ)/(i+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [Hj]
  rw [linearSurcharge,star_card_surcharge ((by decide : 1≤2).trans hmin)]
  change (1/3+starSurcharge (i:ℝ))*((j:ℝ)/(j+1))≤_
  have Hn := star_surcharge_nonneg (show (1:ℝ)≤ i by linarith)
  exact (mul_le_mul_of_nonneg_left Hrat (by linarith only [Hn])).trans (tied_cost_at_most _ hmin)

#print axioms TolerantSamplingDraw.gain_tied_fee_exact
#print axioms TolerantSamplingDraw.gain_tied_fee_cap
end
end FKS
