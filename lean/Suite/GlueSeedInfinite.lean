import Suite.GlueSeedLemma

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

def productDirections (n : ℕ) (M : MX n) : Set (Submodule ℂ (IX n ⊕ IX n → ℂ)) :=
  {W | ∃ (a b : ℂ) (z : IX n → ℂ), productVec a b z ≠ 0 ∧
    productVec a b z ∈ LinearMap.range M.mulVecLin ∧ W = Submodule.span ℂ {productVec a b z}}

private theorem infinite_from_slopes (n : ℕ) (M : MX n)
    (h : ∀ a : ℂ, a ≠ 0 →
      ∃ z : IX n → ℂ, z ≠ 0 ∧ productVec 1 a z ∈ LinearMap.range M.mulVecLin) :
    (productDirections n M).Infinite := by
  classical
  let aa (k : ℕ) : ℂ := (k+1 : ℕ)
  have ha (k : ℕ) : aa k ≠ 0 := by
    change ((k+1 : ℕ) : ℂ) ≠ 0
    exact_mod_cast Nat.succ_ne_zero k
  have hh (k : ℕ) := h (aa k) (ha k)
  choose z hz hzM using hh
  let f (k : ℕ) := Submodule.span ℂ {productVec 1 (aa k) (z k)}
  have inj : Function.Injective f := by
    intro i j he
    have hi : productVec 1 (aa i) (z i) ∈ f i := Submodule.mem_span_singleton_self _
    rw [he] at hi
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hi
    have haa := shift_seed_distinct_slopes n (aa i) (aa j) c (z i) (z j) (hz i) hc.symm
    change ((i+1 : ℕ) : ℂ) = ((j+1 : ℕ) : ℂ) at haa
    exact Nat.add_right_cancel (by exact_mod_cast haa : i+1=j+1)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨k,rfl⟩
  refine ⟨1,aa k,z k,?_,hzM k,rfl⟩
  intro h0
  apply hz k
  funext i
  simpa [productVec] using congrFun h0 (Sum.inl i)

theorem original_shift_seed_infinite_products (n : ℕ) (hn : 3 ≤ n) :
    (productDirections n (seed (shift n) (uCol n))).Infinite ∧
    (productDirections n (ptFirst (seed (shift n) (uCol n)))).Infinite :=
  ⟨infinite_from_slopes n _ (fun a ha => (shift_seed_product_families n hn a ha).1),
   infinite_from_slopes n _ (fun a ha => (shift_seed_product_families n hn a ha).2)⟩

#print axioms original_shift_seed_infinite_products
end LeanSuite.GlueSeed
