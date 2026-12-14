import Suite.FKS
import Mathlib.Combinatorics.Hall.Finite

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E B V : Type} [DecidableEq E] [Fintype E] [DecidableEq B] [DecidableEq V]

/-- A bipartite incidence family with left degree two and right degree
at most two has an injective choice of neighbors. This is the Hall
count in the capacity addendum. -/
theorem two_options_hall (opt : E → Finset B)
    (hopt : ∀ e, (opt e).card=2)
    (hcap : ∀ b, (Finset.univ.filter (fun e => b∈opt e)).card ≤ 2) :
    ∃ pick : E → B, Function.Injective pick ∧ ∀ e, pick e∈opt e := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' opt).mp
  intro S
  let U := S.biUnion opt
  have Hlocal (e : E) (he : e ∈ S) : U.filter (fun b => b∈opt e) = opt e := by
    ext b
    simp only [Finset.mem_filter,and_iff_right_iff_imp]
    intro hb
    exact Finset.mem_biUnion.mpr ⟨e,he,hb⟩
  have Hcount :
      (∑ e ∈ S,(opt e).card) = ∑ b ∈ U,(S.filter (fun e => b∈opt e)).card := by
    calc
      _ = ∑ e ∈ S, (U.filter (fun b => b∈opt e)).card :=
        Finset.sum_congr rfl (fun e he => by rw [Hlocal e he])
      _ = _ := by
        simp_rw [Finset.card_eq_sum_ones,Finset.sum_filter]
        exact Finset.sum_comm
  have Hsum : (∑ e ∈ S,(opt e).card) = 2*S.card := by simp [hopt,nsmul_eq_mul,Nat.mul_comm]
  have Hbound : (∑ b ∈ U,(S.filter (fun e => b∈opt e)).card) ≤ 2*U.card := by
    calc
      _ ≤ ∑ _b ∈ U,(2:ℕ) := by
        apply Finset.sum_le_sum
        intro b hb
        have hsub : S.filter (fun e => b∈opt e) ⊆ Finset.univ.filter (fun e => b∈opt e) := by
          intro e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
        exact (Finset.card_le_card hsub).trans (hcap b)
      _ = _ := by simp [nsmul_eq_mul,Nat.mul_comm]
  change S.card ≤ U.card
  omega

/-- With two eligible endpoints per edge and local buckets of size at
most two, choose one unsplit endpoint in each edge, with at most one
chosen job in every local bucket. Sorting and the bin bounds can now be
proved separately from this exact Hall selection. -/
theorem capacity_choose_unsplit_endpoints
    (eligible : E → Finset V) (bucket : E → V → ℕ)
    (hE : ∀ e, (eligible e).card=2)
    (hB : ∀ v i, (Finset.univ.filter (fun e => v∈eligible e ∧ bucket e v=i)).card ≤ 2) :
    ∃ choose : E → V,
      (∀ e, choose e∈eligible e) ∧ Function.Injective (fun e => (choose e,bucket e (choose e))) := by
  classical
  let opt (e : E) := (eligible e).image (fun v => (v,bucket e v))
  have hopt (e : E) : (opt e).card=2 := by
    dsimp [opt]
    rw [Finset.card_image_of_injective]
    · exact hE e
    · intro v w heq
      exact congrArg Prod.fst heq
  have hcap (b : V×ℕ) : (Finset.univ.filter (fun e => b∈opt e)).card ≤ 2 := by
    have Hb : (Finset.univ.filter (fun e => b∈opt e)) =
        Finset.univ.filter (fun e => b.1∈eligible e ∧ bucket e b.1=b.2) := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,opt,Finset.mem_image]
      constructor
      · rintro ⟨v,hv,H⟩
        obtain ⟨H₁,H₂⟩ := Prod.ext_iff.mp H
        exact ⟨H₁ ▸ hv,H₁ ▸ H₂⟩
      · rintro ⟨H₁,H₂⟩
        exact ⟨b.1,H₁,Prod.ext rfl H₂⟩
    rw [Hb]
    exact hB b.1 b.2
  obtain ⟨pick,hi,hmem⟩ := two_options_hall opt hopt hcap
  let choose (e : E) := (pick e).1
  have HC (e : E) : choose e∈eligible e ∧ (choose e,bucket e (choose e))=pick e := by
    obtain ⟨v,hv,H⟩ := Finset.mem_image.mp (hmem e)
    have hv' : v=choose e := congrArg Prod.fst H
    simpa only [hv'] using And.intro hv H
  exact ⟨choose,fun e => (HC e).1,fun a b H => hi ((HC a).2.symm.trans (H.trans (HC b).2))⟩

#print axioms two_options_hall
#print axioms capacity_choose_unsplit_endpoints
end
end FKS
