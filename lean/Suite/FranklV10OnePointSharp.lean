import Suite.FranklV10ExpectedJoin
import Suite.FranklSharpAndScope

namespace FranklV10OnePointSharp
open Finset Real FranklV10ExpectedJoin
open scoped Classical
noncomputable section

inductive Kind
| empty | full | flexible
deriving Fintype, DecidableEq

def examples : Kind → Finset (Finset Unit)
| .empty => {∅}
| .full => {{()}}
| .flexible => {∅,{()}}

def sharpMass (p a : ℝ) : Kind→ℝ
| .empty => 1-p-a/2
| .full => p-a/2
| .flexible => a

theorem sharpMass_law {p a : ℝ} (ha : 0≤a) (hp₁ : a/2≤p) (hp₂ : a/2≤1-p) :
    (∀ k,0≤sharpMass p a k) ∧ ∑ k,sharpMass p a k=1 := by
  refine ⟨?_,?_⟩
  · intro k; cases k <;> simp [sharpMass] <;> linarith
  · have h : (univ : Finset Kind) = {Kind.empty,Kind.full,Kind.flexible} := by
      ext k; cases k <;> decide
    rw [h]
    simp [sharpMass]
    ring

/-- Family product over a common allowed set has its exact iid mass. -/
theorem allowed_mass {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    (μ : A→ℝ) (S : Finset A) :
    (∑ x ∈ (univ.filter (fun x : J→A => ∀ j,x j∈S)),productMass μ x) =
      (∑ a ∈ S,μ a)^(Fintype.card J) := by
  have h : (univ.filter (fun x : J→A => ∀ j,x j∈S)) = Fintype.piFinset (fun _ : J => S) := by
    ext x; simp
  rw [h]
  unfold productMass
  rw [Finset.sum_prod_piFinset,prod_const,card_univ]

def unionWords {J : Type*} [Fintype J] [DecidableEq J] (x : J→Kind) : Finset (Finset Unit) :=
  (Fintype.piFinset (fun j => examples (x j))).image (fun y => univ.biUnion y)

theorem empty_mem_unionWords {J : Type*} [Fintype J] [DecidableEq J] (x : J→Kind) :
    ∅∈unionWords x ↔ ∀ j,x j≠Kind.full := by
  unfold unionWords
  constructor
  · intro hx j hj
    obtain ⟨y,hy,h⟩ := mem_image.mp hx
    have hY := Fintype.mem_piFinset.mp hy j
    rw [hj] at hY
    have heq : y j=({()}:Finset Unit) := by simpa [examples] using hY
    have hn : ()∈y j := by simp [heq]
    have hU : ()∈univ.biUnion y := mem_biUnion.mpr ⟨j,mem_univ _,hn⟩
    rw [h] at hU
    exact not_mem_empty _ hU
  · intro hx
    refine mem_image.mpr ⟨fun _ => ∅,?_ ,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro j
      have hj := hx j
      cases h : x j <;> simp [examples,h] at *
    · ext u
      simp [mem_biUnion]

theorem full_mem_unionWords {J : Type*} [Fintype J] [DecidableEq J] (x : J→Kind) :
    ({()}:Finset Unit)∈unionWords x ↔ ∃ j,x j≠Kind.empty := by
  unfold unionWords
  constructor
  · intro hx
    obtain ⟨y,hy,h⟩ := mem_image.mp hx
    have hu : ()∈univ.biUnion y := by rw [h]; simp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    refine ⟨j,?_⟩
    intro hn
    have hyj := Fintype.mem_piFinset.mp hy j
    rw [hn] at hyj
    simp [examples] at hyj
    simpa [hyj] using hj
  · rintro ⟨j,hj⟩
    let y : J→Finset Unit := fun k => if x k=Kind.empty then ∅ else {()}
    have hY : y∈Fintype.piFinset (fun k => examples (x k)) := by
      apply Fintype.mem_piFinset.mpr
      intro k; cases h : x k <;> simp [y,h,examples]
    refine mem_image.mpr ⟨y,hY,?_⟩
    ext u
    cases u
    simp only [mem_singleton,true_iff]
    have hjmem : ()∈y j := by
      change () ∈ (if x j=Kind.empty then ∅ else ({()}:Finset Unit))
      rw [if_neg hj]
      simp
    exact ⟨fun _ => trivial,fun _ => mem_biUnion.mpr ⟨j,mem_univ _,hjmem⟩⟩

theorem two_words_event {J : Type*} [Fintype J] [DecidableEq J] (x : J→Kind) :
    (unionWords x).card=2 ↔ (∀ j,x j≠Kind.full) ∧ ∃ j,x j=Kind.flexible := by
  have hU (a : Finset Unit) : a=∅ ∨ a={()} := by
    by_cases h : ()∈a
    · right; ext x; cases x; simp [h]
    · left; ext x; cases x; simp [h]
  have hcard : (unionWords x).card=2 ↔
      ∅∈unionWords x ∧ ({()}:Finset Unit)∈unionWords x := by
    have hs : unionWords x ⊆ ({∅,{()}} : Finset (Finset Unit)) := by
      intro a ha
      simpa using hU a
    constructor
    · intro h
      have he := eq_of_subset_of_card_le hs (by rw [h]; decide)
      rw [he]
      simp
    · intro h
      have he : ({∅,{()}} : Finset (Finset Unit))⊆unionWords x := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h.1
        · exact h.2
      rw [Subset.antisymm hs he]
      decide
  rw [hcard,empty_mem_unionWords,full_mem_unionWords]
  constructor
  · rintro ⟨h,⟨j,hj⟩⟩
    have hh := h j
    exact ⟨h,j,by cases he:x j <;> simp [he] at hj hh ⊢⟩
  · rintro ⟨h,⟨j,hj⟩⟩
    exact ⟨h,j,by simp [hj]⟩

/-- Exact iid probability of two outputs in the three-family sharpness
example in §6, before taking the one-sided derivative. -/
theorem two_words_sharp_mass {J : Type*} [Fintype J] [DecidableEq J] (p a : ℝ) :
    (∑ x ∈ (univ.filter (fun x : J→Kind => (unionWords x).card=2)),productMass (sharpMass p a) x) =
      (1-p+a/2)^(Fintype.card J)-(1-p-a/2)^(Fintype.card J) := by
  let U : Finset (J→Kind) := univ.filter (fun x => ∀ j,x j∈({Kind.empty,Kind.flexible}:Finset Kind))
  let E : Finset (J→Kind) := univ.filter (fun x => ∀ j,x j∈({Kind.empty}:Finset Kind))
  have hsub : E⊆U := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,fun j => by simp [show x j=Kind.empty from mem_singleton.mp (hh j)]⟩
  have he : (univ.filter (fun x : J→Kind => (unionWords x).card=2)) = U \ E := by
    ext x
    simp only [U,E,mem_sdiff,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,two_words_event]
    push_neg
    constructor
    · rintro ⟨hn,⟨j,hj⟩⟩
      refine ⟨?_,j,by simp [hj]⟩
      intro i
      have hi := hn i
      cases h : x i <;> simp [h] at hi ⊢
    · rintro ⟨h,⟨j,hj⟩⟩
      refine ⟨?_,j,(h j).resolve_left hj⟩
      intro i
      rcases h i with h|h <;> simp [h]
  have hU : (∑ x ∈ U,productMass (sharpMass p a) x) = (1-p+a/2)^(Fintype.card J) := by
    dsimp only [U]
    rw [allowed_mass]
    simp [sharpMass]
    ring
  have hE : (∑ x ∈ E,productMass (sharpMass p a) x) = (1-p-a/2)^(Fintype.card J) := by
    dsimp only [E]
    rw [allowed_mass]
    simp [sharpMass]
  have hs : (∑ x ∈ U \ E,productMass (sharpMass p a) x) +
      (∑ x ∈ E,productMass (sharpMass p a) x) =
      ∑ x ∈ U,productMass (sharpMass p a) x := sum_sdiff hsub
  rw [hU,hE] at hs
  rw [he]
  linarith only [hs]

end
end FranklV10OnePointSharp
#print axioms FranklV10OnePointSharp.two_words_sharp_mass
