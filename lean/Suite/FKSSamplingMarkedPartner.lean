import Suite.FKSSamplingTolerantCliques

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem marked_high_edge_exists (ed : E→Finset V) (h : E→ℝ) (s : Finset E)
    (τ delta : ℝ) (n : ℕ) (hne : ∀ e,(ed e).Nonempty) (hnon : ∀ e,0≤h e)
    (hS : s.card≤n) (hτ : 0≤τ) (hp : (n:ℝ)*τ≤1/2) (hD : delta<1/2)
    (g : E) (hg : h g=1)
    (hTest : (∑ e∈insertionMove ed s {g},h e)≤(∑ e∈s,h e)+delta) :
    (priceHigh h τ s).Nonempty := by
  classical
  by_contra H
  have HA (e : E) (he : e∈s) : h e<τ :=
    lt_of_not_ge (fun H' => H ⟨e,Finset.mem_filter.mpr ⟨he,H'⟩⟩)
  have HS : (∑ e∈s,h e)≤1/2 := by
    calc
      _ ≤ ∑ _e∈s,τ := Finset.sum_le_sum (fun e he => (HA e he).le)
      _ = (s.card:ℝ)*τ := by simp [nsmul_eq_mul]
      _ ≤ (n:ℝ)*τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hτ
      _ ≤ _ := hp
  have HB := approximate_insertion_loss_bound ed h s {g} hne delta hTest
  simp only [Finset.sum_singleton,Finset.singleton_biUnion,hg] at HB
  have hBl : (∑ e∈blockers ed s g,h e)≤∑ e∈s,h e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => hnon e)
  linarith only [HB,hBl,HS,hD]

def acceptableSinglePartner (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (s : Finset E) (e f : E) : Prop :=
  τ≤h f ∧ blockers ed (priceHigh h τ s) f={e} ∧
    lowInterference ed h τ s f≤σ*τ ∧ h e-2*σ*τ≤h f

/-- The potential cheap single-link partners of a fixed marked high
    edge form an actual intersecting family. -/
theorem acceptable_single_partners_intersect (ed : E→Finset V) (h : E→ℝ)
    (s : Finset E) (e f g : E) (τ σ : ℝ)
    (hτ : 0<τ) (hσ : σ≤1/1000) (hE : τ≤h e)
    (hne : ∀ e,(ed e).Nonempty) (hnon : ∀ e,0≤h e)
    (hf : acceptableSinglePartner ed h τ σ s e f)
    (hg : acceptableSinglePartner ed h τ σ s e g)
    (hTest : Disjoint (ed f) (ed g) →
      (∑ q∈insertionMove ed s {f,g},h q)≤(∑ q∈s,h q)+σ*τ) :
    (ed f∩ed g).Nonempty := by
  classical
  by_cases H : f=g
  · rw [H,Finset.inter_self]
    exact hne g
  by_contra hNo
  have hD : Disjoint (ed f) (ed g) := by
    by_contra H
    exact hNo (Finset.not_disjoint_iff_nonempty_inter.mp H)
  have hpivot (j : E) (hj : j∈({f,g}:Finset E)) : e∈blockers ed s j := by
    have hj' : blockers ed (priceHigh h τ s) j={e} := by
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hf.2.1
      · rw [Finset.mem_singleton.mp hj]
        exact hg.2.1
    have H : e∈blockers ed (priceHigh h τ s) j := by rw [hj']; simp
    obtain ⟨hS,hI⟩ := Finset.mem_filter.mp H
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,hI⟩
  have HI := approximate_common_pivot_deficit ed h s {f,g} hne hnon e
    ⟨f,Finset.mem_insert_self _ _⟩ hpivot (σ*τ) (hTest hD)
  rw [Finset.card_pair H,Finset.sum_insert (by simp [H]),Finset.sum_singleton] at HI
  rw [weight_blockers_high_low ed h τ s f,weight_blockers_high_low ed h τ s g] at HI
  simp only [loss,hf.2.1,hg.2.1,Finset.sum_singleton] at HI
  norm_num at HI
  have Hσ := mul_le_mul_of_nonneg_right hσ hτ.le
  have h1 := hf.2.2.1
  have h2 := hf.2.2.2
  have h3 := hg.2.2.1
  have h4 := hg.2.2.2
  nlinarith only [HI,Hσ,h1,h2,h3,h4,hE,hτ]

#print axioms marked_high_edge_exists
#print axioms acceptable_single_partners_intersect
end
end FKS
