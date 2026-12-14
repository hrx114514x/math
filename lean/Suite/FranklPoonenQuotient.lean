import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

namespace FranklPoonenQuotient
open Finset
variable {V : Type*} [DecidableEq V]

def occurrence (F : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  F.filter (fun A => x ∈ A)

def compressSet (F : Finset (Finset V)) (A : Finset V) : Finset (Finset (Finset V)) :=
  A.image (occurrence F)

def compressed (F : Finset (Finset V)) : Finset (Finset (Finset (Finset V))) :=
  F.image (compressSet F)

def UnionClosed {T : Type*} [DecidableEq T] (F : Finset (Finset T)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

theorem occurrence_mem (F : Finset (Finset V)) (A : Finset V) (hA : A ∈ F) (x : V) :
    occurrence F x ∈ compressSet F A ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    have hy' : A ∈ occurrence F y := mem_filter.mpr ⟨hA,hy⟩
    rw [he] at hy'
    exact (mem_filter.mp hy').2
  · intro h
    exact mem_image.mpr ⟨x,h,rfl⟩

theorem compress_inj (F : Finset (Finset V)) :
    (F : Set (Finset V)).InjOn (compressSet F) := by
  intro A hA B hB hh
  ext x
  rw [← occurrence_mem F A hA x, hh, occurrence_mem F B hB x]

theorem compress_card (F : Finset (Finset V)) : (compressed F).card = F.card :=
  Finset.card_image_of_injOn (compress_inj F)

theorem compress_closed (F : Finset (Finset V)) (hF : UnionClosed F) :
    UnionClosed (compressed F) := by
  intro A hA B hB
  obtain ⟨A',hA',rfl⟩ := mem_image.mp hA
  obtain ⟨B',hB',rfl⟩ := mem_image.mp hB
  refine mem_image.mpr ⟨A' ∪ B',hF A' hA' B' hB',?_⟩
  exact Finset.image_union A' B'

theorem compress_separating (F : Finset (Finset V))
    (a b : Finset (Finset V)) (ha : ∃ A ∈ compressed F, a ∈ A)
    (hb : ∃ A ∈ compressed F, b ∈ A)
    (h : ∀ A ∈ compressed F, a ∈ A ↔ b ∈ A) :
    a = b := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨A',_,rfl⟩ := mem_image.mp hA
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨B,hB,hb⟩ := hb
  obtain ⟨B',_,rfl⟩ := mem_image.mp hB
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  ext C
  simp only [occurrence, mem_filter]
  by_cases hC : C ∈ F
  · have he := h (compressSet F C) (mem_image.mpr ⟨C,hC,rfl⟩)
    rw [occurrence_mem F C hC,occurrence_mem F C hC] at he
    simp [hC,he]
  · simp [hC]

theorem occurrence_count_preserved (F : Finset (Finset V)) (x : V) :
    ((compressed F).filter (fun S => occurrence F x ∈ S)).card =
       (occurrence F x).card := by
  have hf : (compressed F).filter (fun S => occurrence F x ∈ S) =
        (occurrence F x).image (compressSet F) := by
    ext A
    constructor
    · intro ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
      refine mem_image.mpr ⟨B, mem_filter.mpr ⟨hB,?_⟩,rfl⟩
      exact (occurrence_mem F B hB x).mp (mem_filter.mp ha).2
    · intro ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
      obtain ⟨hm,hx⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_image.mpr ⟨B,hm,rfl⟩,(occurrence_mem F B hm x).mpr hx⟩
  rw [hf, Finset.card_image_of_injOn]
  exact (compress_inj F).mono (fun _ h => (mem_filter.mp h).1)

/-- Merging identical columns is a true reduction of the half-frequency claim
to separated families: the supplied half-frequency element of the compressed
family pulls back to an element of the original family with the same count. -/
theorem half_frequency_pulls_back (F : Finset (Finset V)) (a : Finset (Finset V))
    (ha : ∃ A ∈ compressed F, a ∈ A)
    (hh : (compressed F).card ≤ 2*((compressed F).filter (fun A => a ∈ A)).card) :
    ∃ x : V, F.card ≤ 2*(occurrence F x).card := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  rw [compress_card, occurrence_count_preserved] at hh
  exact ⟨x,hh⟩

def Separating {T : Type*} [DecidableEq T] (G : Finset (Finset T)) : Prop :=
  ∀ a ∈ G.biUnion id, ∀ b ∈ G.biUnion id, (∀ A ∈ G, a ∈ A ↔ b ∈ A) → a = b

theorem powerset_half {T : Type*} [DecidableEq T] (U : Finset T) (t : T) (ht : t ∈ U) :
    U.powerset.card ≤ 2 * (U.powerset.filter (fun A => t ∈ A)).card := by
  let H := U.powerset.filter (fun A => t ∈ A)
  let L := U.powerset.filter (fun A => t ∉ A)
  have h : L.card ≤ H.card := by
    apply card_le_card_of_injOn (insert t)
    · intro A hA
      have hAu := mem_powerset.mp (mem_filter.mp hA).1
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht hAu), mem_insert_self ..⟩
    · intro A hA B hB hh
      have ha := (mem_filter.mp hA).2
      have hb := (mem_filter.mp hB).2
      have hh' := congrArg (fun C : Finset T => C.erase t) hh
      simpa [erase_insert,ha,hb,erase_eq_of_not_mem] using hh'
  have hsum : H.card+L.card=U.powerset.card :=
    filter_card_add_filter_neg_card_eq_card _
  change U.powerset.card ≤ 2 * H.card
  omega

/-- Poonen strict separation conjecture implies Frankl (the quotient direction
of poonen.md); no assumptions are made about the other direction. -/
theorem poonen_implies_frankl
    (poonen : ∀ G : Finset (Finset (Finset (Finset V))), UnionClosed G →
      Separating G → (G.biUnion id).Nonempty →
      G = (G.biUnion id).powerset ∨
        ∃ t ∈ G.biUnion id, G.card < 2*(G.filter (fun A => t ∈ A)).card)
    (F : Finset (Finset V)) (hF : UnionClosed F) (hne : (F.biUnion id).Nonempty) :
    ∃ t : V, F.card ≤ 2*(occurrence F t).card := by
  have hsep : Separating (compressed F) := by
    intro a ha b hb h
    exact compress_separating F a b
      (by simpa only [mem_biUnion,id_eq] using ha)
      (by simpa only [mem_biUnion,id_eq] using hb) h
  have hcne : ((compressed F).biUnion id).Nonempty := by
    obtain ⟨t,ht⟩ := hne
    obtain ⟨A,hA,htA⟩ := mem_biUnion.mp ht
    exact ⟨occurrence F t,mem_biUnion.mpr
      ⟨compressSet F A,mem_image.mpr ⟨A,hA,rfl⟩,mem_image.mpr ⟨t,htA,rfl⟩⟩⟩
  rcases poonen (compressed F) (compress_closed F hF) hsep hcne with he | ⟨t,ht,hh⟩
  · obtain ⟨t,ht⟩ := hcne
    refine half_frequency_pulls_back F t (by simpa only [mem_biUnion,id_eq] using ht) ?_
    simpa only [←he] using powerset_half _ t ht
  · exact half_frequency_pulls_back F t (by simpa only [mem_biUnion,id_eq] using ht) hh.le

end FranklPoonenQuotient

#print axioms FranklPoonenQuotient.compress_separating
#print axioms FranklPoonenQuotient.compress_closed
#print axioms FranklPoonenQuotient.half_frequency_pulls_back

#print axioms FranklPoonenQuotient.poonen_implies_frankl
