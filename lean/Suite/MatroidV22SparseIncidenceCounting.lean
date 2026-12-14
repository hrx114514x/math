import Suite.MatroidV22SparseLiteralPrices
import Suite.MatroidV10SparsePrivateBudget

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]

/-- Finite weighted handshake identity, with one color and one pivot
attached to each counted client incidence. -/
theorem sparse_real_client_incidence_sum
    (F : Finset (E×C)) (hit : E×C→E→Prop) (w : E→ℝ) :
    (∑ i∈F,rankLoad w (Finset.univ.filter (hit i)))=
      ∑ a : E,(((F.filter (fun i => hit i a)).card:ℝ)*w a) := by
  classical
  unfold rankLoad
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

/-- Count possible ordinary pivot rows incident to a fixed label via
the actual blocking colors. Distinct rows in the same color cannot
both hit that label when the original pivots are independent. -/
theorem sparse_client_count_le_blocking_colors
    (F : Finset (E×C)) (hit : E×C→E→Prop) (block : C→E→Prop) (a : E)
    (hBlock : ∀ i∈F,hit i a → block i.2 a)
    (hUnique : ∀ i∈F,∀ j∈F,hit i a → hit j a → i.2=j.2 → i.1=j.1) :
    (F.filter (fun i => hit i a)).card≤((Finset.univ : Finset C).filter (fun c => block c a)).card := by
  classical
  let U := F.filter (fun i => hit i a)
  have hi : Set.InjOn Prod.snd (↑U : Set (E×C)) := by
    intro i hi j hj hh
    have hI := Finset.mem_filter.mp hi
    have hJ := Finset.mem_filter.mp hj
    exact Prod.ext (hUnique i hI.1 j hJ.1 hI.2 hJ.2 hh) hh
  rw [← Finset.card_image_of_injOn hi]
  apply Finset.card_le_card
  intro c hc
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
  have hh := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hBlock i hh.1 hh.2⟩

/-- A sum of incidence weights over finitely many rows whose fibers do
not repeat in the same color. The mass with ≥2 blockers costs ≤2ρ;
with a single blocker its multiplicity is at most one. -/
theorem sparse_client_multi_or_single_bound
    (U : Finset E) (deg count : E→ℕ) (x : E→ℝ) (hx : ∀ e,0≤x e)
    (T : Finset E) (hCount : ∀ e,count e≤deg e)
    (hOutside : ∀ e,e∉U → count e=0)
    (hTransfer : ∀ e∈U,deg e=1 → 0<count e → e∈T) :
    (∑ e : E,(count e:ℝ)*x e)≤
      2*(∑ e∈U,((deg e-1:ℕ):ℝ)*x e)+rankLoad x (U∩T) := by
  classical
  have hSub : (∑ e : E,(count e:ℝ)*x e)=∑ e∈U,(count e:ℝ)*x e := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he => by rw [hOutside e he,Nat.cast_zero,zero_mul])
  rw [hSub]
  calc
    _ ≤ ∑ e∈U,((if 2≤deg e then (deg e:ℝ)*x e else 0)+(if e∈T then x e else 0)) := by
      apply Finset.sum_le_sum
      intro e he
      by_cases hc : 2≤deg e
      · rw [if_pos hc]
        have hb : 0≤(if e∈T then x e else 0) := by split <;> simp [hx]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hCount e) (hx e)).trans (le_add_of_nonneg_right hb)
      · rw [if_neg hc,zero_add]
        by_cases hn : 0<count e
        · have hd : deg e=1 := by have hh := hCount e; omega
          rw [if_pos (hTransfer e he hd hn)]
          have hd' : count e=1 := by have hh := hCount e; omega
          simp [hd']
        · have hh : count e=0 := by omega
          rw [hh,Nat.cast_zero,zero_mul]
          split <;> simp [hx]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter (p := fun e => e∈T),Finset.filter_mem_eq_inter]
      exact add_le_add_right (sparse_multiple_blocker_total U deg x hx) _

#print axioms sparse_real_client_incidence_sum
#print axioms sparse_client_count_le_blocking_colors
#print axioms sparse_client_multi_or_single_bound
end
end MatroidBounds
