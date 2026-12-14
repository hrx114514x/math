import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace PPTRank

/-- Bounded chain-level form of strict filtration nilpotence. The
hypothesis is exactly the result of annihilation on horizontal homology:
multiplication pushes each filtered cycle one step to the right, after
subtracting an actual total boundary. -/
theorem consecutive_twist_iteration_is_boundary_from_chain_filtration
    {R : Type*} [Ring R] {Z Y : ℕ→Type*}
    [∀ n,AddCommGroup (Z n)] [∀ n,Module R (Z n)]
    [∀ n,AddCommGroup (Y n)] [∀ n,Module R (Y n)]
    (T : ∀ n,Z n→ₗ[R] Z (n+1)) (P : ∀ n,Y n→ₗ[R] Y (n+1))
    (D : ∀ n,Y n→ₗ[R] Z n)
    (comm : ∀ n y,T n (D n y)=D (n+1) (P n y))
    (F : ∀ n,ℕ→Set (Z n)) (L : ℕ) (first : F 0 0=⊤) (ends : F L L⊆{0})
    (raises : ∀ n j z,z∈F n j→∃ z'∈F (n+1) (j+1),∃ y,
      T n z=z'+D (n+1) y)
    (iter : ∀ n,Z 0→Z n)
    (iter0 : ∀ x,iter 0 x=x) (iterStep : ∀ n x,iter (n+1) x=T n (iter n x))
    (x : Z 0) : ∃ y,iter L x=D L y := by
  have h (n : ℕ) : ∃ z∈F n n, ∃ y,iter n x=z+D n y := by
    induction n with
    | zero =>
      refine ⟨x,?_,0,?_⟩
      · rw [first]
        trivial
      · rw [iter0,map_zero,add_zero]
    | succ n ih =>
      obtain ⟨z,hz,y,hEq⟩ := ih
      obtain ⟨z',hz',y',hT⟩ := raises n n z hz
      refine ⟨z',hz',y'+P n y,?_⟩
      rw [iterStep,hEq,map_add,hT,comm,map_add,add_assoc]
  obtain ⟨z,hz,y,he⟩ := h L
  have hz0 : z=0 := ends hz
  exact ⟨y,by simpa only [hz0,zero_add] using he⟩

#print axioms consecutive_twist_iteration_is_boundary_from_chain_filtration
end PPTRank
