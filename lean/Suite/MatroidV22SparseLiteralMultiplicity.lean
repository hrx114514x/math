import Suite.MatroidV22SparseActualRows
import Suite.MatroidV10SparsePressureReversal

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

def sparseOrdinaryMultiplicity (part : C→E→B) (ordinary : C×B→Prop) (e a : E) : ℝ :=
  ((Finset.univ.filter (fun c => a∈sparseOrdinaryFiber part ordinary c e)).card:ℝ)

theorem sparse_ordinary_multiplicity_symm
    (part : C→E→B) (ordinary : C×B→Prop) (e a : E) :
    sparseOrdinaryMultiplicity part ordinary e a=sparseOrdinaryMultiplicity part ordinary a e := by
  unfold sparseOrdinaryMultiplicity
  congr 2
  ext c
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,sparse_mem_ordinary_fiber]
  constructor
  · rintro ⟨h,he⟩
    exact ⟨by simpa only [he] using h,he.symm⟩
  · rintro ⟨h,he⟩
    exact ⟨by simpa only [he] using h,he.symm⟩

theorem sparse_pressure_exact_multiplicity_formula
    (part : C→E→B) (ordinary : C×B→Prop) (x : E→ℝ) (p : E→E→Prop) (e : E) :
    sparsePricePressure part ordinary x p e=
    ∑ a∈Finset.univ.filter (p e),x a*sparseOrdinaryMultiplicity part ordinary e a := by
  classical
  let fib (c : C) := sparseOrdinaryFiber part ordinary c e
  have hFilters (c : C) : (fib c).filter (p e)=
      (Finset.univ.filter (p e)).filter (fun a => a∈fib c) := by ext a; simp [and_comm]
  unfold sparsePricePressure rankLoad
  simp_rw [show ∀ c,sparseOrdinaryFiber part ordinary c e=fib c from fun _ => rfl,hFilters]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hp : p e a
  · simp only [hp,if_true]
    rw [← Finset.sum_filter]
    unfold sparseOrdinaryMultiplicity
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  
  · simp [hp]

/-- Original neighborhood mass is dominated by the color-multiplicity
sum on any price filter that excludes the queried label itself. -/
theorem sparse_neighborhood_price_pressure_le
    (part : C→E→B) (ordinary : C×B→Prop) (x : E→ℝ)
    (hx : ∀ e,0≤x e) (p : E→E→Prop) (e : E) (hne : ¬p e e) :
    rankLoad x ((sparseOrdinaryNeighbors part ordinary e).filter (p e))≤
      sparsePricePressure part ordinary x p e := by
  classical
  rw [sparse_pressure_exact_multiplicity_formula]
  unfold rankLoad
  let F := (sparseOrdinaryNeighbors part ordinary e).filter (p e)
  let T := (Finset.univ : Finset E).filter (p e)
  have hS : F⊆T := fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  calc
    _ ≤ ∑ a∈F,x a*sparseOrdinaryMultiplicity part ordinary e a := by
      apply Finset.sum_le_sum
      intro a ha
      have hA := Finset.mem_filter.mp ha
      have hOrd := (sparse_mem_ordinary_neighbors part ordinary a e).mp hA.1
      rcases hOrd with h|⟨c,hc,ho⟩
      · subst a; exact (hne hA.2).elim
      · have h1 : 1≤sparseOrdinaryMultiplicity part ordinary e a := by
          unfold sparseOrdinaryMultiplicity
          exact_mod_cast (Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (sparse_mem_ordinary_fiber part ordinary c a e).mpr ⟨ho,hc⟩⟩⟩)
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left h1 (hx a))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun a _ _ => mul_nonneg (hx a) (by
      unfold sparseOrdinaryMultiplicity; positivity))

#print axioms sparse_ordinary_multiplicity_symm
#print axioms sparse_pressure_exact_multiplicity_formula
#print axioms sparse_neighborhood_price_pressure_le
end
end MatroidBounds
