import Suite.MatroidV22SparseEqualityRigidity

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C V J : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]
  [DecidableEq V] [DecidableEq J]

/-- Converse of Corollary 4 before normalizing the integral optimum.
Only the incidence facts needed by the converse are assumed. -/
theorem sparse_exact_equality_converse
    (r : C→Finset E→ℕ) (slot : C→E→V) (col : V→C)
    (hCol : ∀ c e,col (slot c e)=c)
    (hR : ∀ c T,r c T=(T.image (slot c)).card)
    (G : Finset J) (A : J→Finset E) (d : ℕ) (hd : 0<d)
    (x q : E→ℝ) (price : J→ℝ) (hp : ∀ g∈G,0<price g)
    (hCover : Finset.univ=G.biUnion A)
    (hDis : Set.PairwiseDisjoint (↑G : Set J) A)
    (hConst : ∀ g∈G,∀ e∈A g,q e=price g)
    (hMass : ∀ g∈G,rankLoad x (A g)=d)
    (hMeet : ∀ g∈G,∀ a∈A g,∀ b∈A g,∃ c,slot c a=slot c b)
    (hSep : ∀ i∈G,∀ j∈G,i≠j → ∀ a∈A i,∀ b∈A j,∀ c,slot c a≠slot c b) :
    (Critical.objective q x=(d:ℝ)*(∑ g∈G,price g)) ∧
    (∃ S,commonRankIndependent r S ∧ rankLoad q S=∑ g∈G,price g) ∧
    (∀ S,commonRankIndependent r S → rankLoad q S≤∑ g∈G,price g) := by
  classical
  have hNon (g : J) (hg : g∈G) : (A g).Nonempty := by
    by_contra h
    have hh := hMass g hg
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hh
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    simp [rankLoad] at hh
    linarith
  have obj : Critical.objective q x=(d:ℝ)*(∑ g∈G,price g) := by
    unfold Critical.objective
    rw [hCover,Finset.sum_biUnion hDis,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    calc
      _ = ∑ e∈A g,price g*x e :=
        Finset.sum_congr rfl (fun e he => by rw [hConst g hg e he])
      _ = price g*rankLoad x (A g) := (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [hMass g hg,mul_comm]
  choose a ha using hNon
  let T (g : J) : Finset E := if hg : g∈G then {a g hg} else ∅
  have hSub (g : J) (hg : g∈G) : T g⊆A g := by
    simpa only [T,dif_pos hg,Finset.singleton_subset_iff] using ha g hg
  have hDisT : Set.PairwiseDisjoint (↑G : Set J) T := fun i hi j hj hij =>
    (hDis hi hj hij).mono (hSub i hi) (hSub j hj)
  refine ⟨obj,⟨G.biUnion T,?_,?_⟩,?_⟩
  · intro c
    rw [hR,Finset.card_image_of_injOn]
    intro a' ha' b' hb' hab
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp ha'
    obtain ⟨j,hj,hbj⟩ := Finset.mem_biUnion.mp hb'
    by_cases h : i=j
    · subst j
      simp only [T,dif_pos hi,Finset.mem_singleton] at hai hbj
      exact hai.trans hbj.symm
    · exact False.elim (hSep i hi j hj h a' (hSub i hi hai) b' (hSub j hj hbj) c hab)
  · unfold rankLoad
    rw [Finset.sum_biUnion hDisT]
    apply Finset.sum_congr rfl
    intro g hg
    simp only [T,dif_pos hg,Finset.sum_singleton]
    exact hConst g hg _ (ha g hg)
  · intro S hS
    let R (g : J) := S∩A g
    have hSR : S=G.biUnion R := by
      ext a
      constructor
      · intro ha
        have hh : a∈Finset.univ := Finset.mem_univ _
        rw [hCover] at hh
        obtain ⟨g,hg,ha'⟩ := Finset.mem_biUnion.mp hh
        exact Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_inter.mpr ⟨ha,ha'⟩⟩
      · intro ha
        obtain ⟨g,hg,ha'⟩ := Finset.mem_biUnion.mp ha
        exact (Finset.mem_inter.mp ha').1
    have hDisR : Set.PairwiseDisjoint (↑G : Set J) R := fun i hi j hj hij =>
      (hDis hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
    unfold rankLoad
    rw [hSR,Finset.sum_biUnion hDisR]
    apply Finset.sum_le_sum
    intro g hg
    have hCard : (R g).card≤1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨c,h⟩ := hMeet g hg a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2
      have hh := hS c
      rw [hR] at hh
      exact (Finset.card_image_iff.mp hh) (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 h
    calc
      _ = ∑ e∈R g,price g := Finset.sum_congr rfl (fun e he => hConst g hg e (Finset.mem_inter.mp he).2)
      _ = ((R g).card:ℝ)*price g := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right (show ((R g).card:ℝ)≤1 by exact_mod_cast hCard) (hp g hg).le

#print axioms sparse_exact_equality_converse
end
end MatroidBounds
