import Suite.FranklV10JoinRectangle
import Suite.FranklV10HeadAccounting

namespace FranklV10JoinUnion
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10HeadAccounting
  FranklV10JoinRectangle
open scoped Classical
noncomputable section

variable {L T : Type*} [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
variable {I : L → Type*} [∀ l,Fintype (I l)] [∀ l,DecidableEq (I l)]
abbrev J := Sigma I

def allSizes (n : ∀ l,I l → ℕ) (j : Sigma I) := sizes (n j.1) j.2

def readComponent (n : ∀ l,I l → ℕ) (x : Sigma I → ℕ) (l : L) : G (n l) :=
  fun j => ⟨min (x ⟨l,j⟩-1) (n l j),Nat.lt_succ_of_le (min_le_right _ _)⟩

def unionOf (n : ∀ l,I l → ℕ) (F : ∀ l,G (n l) → Finset T) (x : Sigma I → ℕ) :=
  univ.biUnion (fun l => F l (readComponent n x l))

def unionFamily (n : ∀ l,I l → ℕ) (F : ∀ l,G (n l) → Finset T) : Finset (Finset T) :=
  univ.image (fun (x : ∀ l,G (n l)) => univ.biUnion (fun l => F l (x l)))

theorem read_exact {n : ∀ l,I l → ℕ} {x : Sigma I → ℕ} (hx : admissible (allSizes n) x)
    (l : L) (j : I l) : value (readComponent n x l) j = x ⟨l,j⟩ := by
  have h := hx ⟨l,j⟩
  simp only [allSizes,sizes] at h
  change min (x ⟨l,j⟩-1) (n l j)+1=x ⟨l,j⟩
  rw [min_eq_left (by omega)]
  omega

theorem union_image_eq (n : ∀ l,I l → ℕ) (F : ∀ l,G (n l) → Finset T) :
    ((grid (allSizes n)).image (unionOf n F))=unionFamily n F := by
  ext S
  constructor
  · intro hx
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨readComponent n x,mem_univ _,rfl⟩
  · intro hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    let x : Sigma I → ℕ := fun j => value (u j.1) j.2
    have hx' : x∈grid (allSizes n) := mem_grid.mpr (fun j => value_admissible (u j.1) j.2)
    refine mem_image.mpr ⟨x,hx',?_⟩
    have he : readComponent n x=u := by
      ext l j
      have hh := read_exact (mem_grid.mp hx') l j
      change ((readComponent n x l) j).val+1=(u l j).val+1 at hh
      omega
    unfold unionOf
    rw [he]

def possible (n : ∀ l,I l → ℕ) (F : ∀ l,G (n l) → Finset T) (l : L) (t : T) :=
  ∃ x,t∉F l x

def bounds (n : ∀ l,I l → ℕ) (F : ∀ l,G (n l) → Finset T)
    (hF : ∀ l a b,F l (a⊔b)=F l a ∪ F l b) (l : L) (t : T) : G (n l) :=
  if h : possible n F l t then Classical.choose (show ∃ u,∀ a,t∉F l a ↔ a≤u from by
    rcases FranklJoinGrid.absence_rectangle (F l) (hF l) t with ht | ht
    · exact (h.elim (fun x hx => hx (ht x))).elim
    · exact ht)
  else FranklJoinGrid.topPoint (n l)

theorem bounds_spec {n : ∀ l,I l → ℕ} {F : ∀ l,G (n l) → Finset T}
    (hF : ∀ l a b,F l (a⊔b)=F l a ∪ F l b) (l : L) (t : T) (ht : possible n F l t)
    (x : G (n l)) :
    t∉F l x ↔ x≤bounds n F hF l t := by
  rw [bounds,dif_pos ht]
  exact Classical.choose_spec (show ∃ u,∀ a,t∉F l a ↔ a≤u from by
    rcases FranklJoinGrid.absence_rectangle (F l) (hF l) t with ha | ha
    · exact (ht.elim (fun x hx => hx (ha x))).elim
    · exact ha) x

def allPossible (n : ∀ l,I l → ℕ) (F : ∀ l,G (n l) → Finset T) :=
  univ.filter (fun t => ∀ l,possible n F l t)

def joinedThreshold (n : ∀ l,I l → ℕ) (F : ∀ l,G (n l) → Finset T)
    (hF : ∀ l a b,F l (a⊔b)=F l a ∪ F l b) (t : T) (j : Sigma I) :=
  value (bounds n F hF j.1 t) j.2

theorem union_absence {n : ∀ l,I l → ℕ} {F : ∀ l,G (n l) → Finset T}
    (hF : ∀ l a b,F l (a⊔b)=F l a ∪ F l b) {x : Sigma I → ℕ} {t : T}
    (hx : admissible (allSizes n) x) :
    t∉unionOf n F x ↔ t∈allPossible n F ∧ x≤joinedThreshold n F hF t := by
  have he : (t∉unionOf n F x) ↔ ∀ l,t∉F l (readComponent n x l) := by
    simp [unionOf,mem_biUnion]
  rw [he]
  constructor
  · intro h
    have hs (l : L) : possible n F l t := ⟨_,h l⟩
    refine ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,?_⟩
    intro j
    have hh := (value_le_iff.mpr ((bounds_spec hF j.1 t (hs j.1) _).mp (h j.1))) j.2
    rw [read_exact hx] at hh
    exact hh
  · rintro ⟨ht,h⟩ l
    apply (bounds_spec hF l t ((mem_filter.mp ht).2 l) _).mpr
    apply value_le_iff.mp
    intro j
    rw [read_exact hx]
    exact h ⟨l,j⟩

theorem private_bound_eq {n : ∀ l,I l → ℕ} {F : ∀ l,G (n l) → Finset T}
    (hF : ∀ l a b,F l (a⊔b)=F l a ∪ F l b) {l : L} {i : I l} {k : ℕ} {t : T}
    (hk : k<n l i) (ht : ∀ x : G (n l),t∉F l x ↔ (x i).val≤k) :
    bounds n F hF l t = Function.update (FranklJoinGrid.topPoint (n l)) i ⟨k,by omega⟩ := by
  let u : G (n l) := Function.update (FranklJoinGrid.topPoint (n l)) i ⟨k,by omega⟩
  have hV : ∀ x : G (n l),t∉F l x ↔ x≤u := by
    intro x
    rw [ht]
    constructor
    · intro hh j
      by_cases he : j=i
      · subst j; simpa [u] using hh
      · simpa [u,Function.update_of_ne he] using FranklJoinGrid.at_most_top (n l) x j
    · intro hh
      simpa [u] using hh i
  have hP : possible n F l t := ⟨u,(hV u).mpr le_rfl⟩
  exact le_antisymm ((hV _).mp ((bounds_spec hF l t hP _).mpr le_rfl))
    ((bounds_spec hF l t hP _).mp ((hV _).mpr le_rfl))

theorem never_absent_fraction_zero {n : ∀ l,I l → ℕ} {F : ∀ l,G (n l) → Finset T}
    {l : L} {t : T} (ht : ¬possible n F l t) : 1-frequency (F l) t=0 := by
  rw [absence_fraction]
  have he : (univ.filter (fun x : G (n l) => t∉F l x)) = ∅ := by
    ext x
    simp only [mem_filter,mem_univ,true_and,not_mem_empty,iff_false]
    exact fun hx => ht ⟨x,hx⟩
  simp [he]

end
end FranklV10JoinUnion
#print axioms FranklV10JoinUnion.union_absence
#print axioms FranklV10JoinUnion.private_bound_eq
