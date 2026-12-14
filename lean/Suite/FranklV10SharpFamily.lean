import Suite.FranklV10SharpLimit
import Suite.FranklV10JoinRectangle

namespace FranklV10SharpFamily
open Finset Real FranklV10OnePointSharp FranklV10JoinRectangle
open scoped Classical
noncomputable section

def n : Kind → Unit → ℕ
| .empty => fun _ => 0
| .full => fun _ => 0
| .flexible => fun _ => 1

def family : ∀ k : Kind,G (n k)→Finset Unit
| .empty => fun _ => ∅
| .full => fun _ => {()}
| .flexible => fun x => if (x ()).val=0 then ∅ else {()}

theorem family_join (k : Kind) (x y : G (n k)) :
    family k (x⊔y)=family k x ∪ family k y := by
  cases k with
  | empty => simp [family]
  | full => simp [family]
  | flexible =>
    have he : ((x⊔y) ()).val=max (x ()).val (y ()).val := rfl
    simp only [family,he]
    by_cases hx : (x ()).val=0
    · by_cases hy : (y ()).val=0
      · simp [hx,hy]
      · simp [hx,hy]
    · by_cases hy : (y ()).val=0
      · simp [hx,hy]
      · have hn : max (x ()).val (y ()).val ≠ 0 := by
          have h := le_max_left (x ()).val (y ()).val
          omega
        simp [hn,hx,hy]

theorem family_injective (k : Kind) : Function.Injective (family k) := by
  intro x y h
  funext j
  cases j
  apply Fin.ext
  change (x ()).val=(y ()).val
  cases k with
  | empty =>
    have hx := (x ()).isLt
    have hy := (y ()).isLt
    change (x ()).val<1 at hx
    change (y ()).val<1 at hy
    omega
  | full =>
    have hx := (x ()).isLt
    have hy := (y ()).isLt
    change (x ()).val<1 at hx
    change (y ()).val<1 at hy
    omega
  | flexible =>
    have hx := (x ()).isLt
    have hy := (y ()).isLt
    norm_num [n] at hx hy
    by_cases hz : (x ()).val=0 <;> by_cases hw : (y ()).val=0
    · omega
    · exfalso
      exact (by decide : (∅:Finset Unit)≠{()}) (by simpa [family,hz,hw] using h)
    · exfalso
      exact (by decide : ({()}:Finset Unit)≠∅) (by simpa [family,hz,hw] using h)
    · omega

theorem family_words (k : Kind) : (univ.image (family k))=examples k := by
  cases k with
  | empty =>
    ext A
    simp [family,examples,eq_comm]
  | full =>
    ext A
    simp [family,examples,eq_comm]
  | flexible =>
    ext A
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      by_cases hx : (x ()).val=0 <;> simp [family,examples,hx]
    · intro h
      simp only [examples,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact mem_image.mpr ⟨fun _ => ⟨0,by simp [n]⟩,mem_univ _,by simp [family]⟩
      · exact mem_image.mpr ⟨fun _ => ⟨1,by simp [n]⟩,mem_univ _,by simp [family]⟩

theorem presence_frequency (k : Kind) :
    frequency (family k) () =
      match k with | .empty => 0 | .full => 1 | .flexible => 1/2 := by
  cases k with
  | empty => simp [frequency,family]
  | full => simp [frequency,family,input_card,n,sizes]
  | flexible =>
    let x : G (n .flexible) := fun _ => ⟨1,by simp [n]⟩
    have hx : (univ.filter (fun a : G (n .flexible) => ()∈family .flexible a))={x} := by
      ext y
      simp [family]
      constructor
      · intro h
        funext j
        cases j
        apply Fin.ext
        have hy := (y ()).isLt
        norm_num [n] at hy
        change (y ()).val = 1
        have hne : y ()≠0 := by intro hz; simpa [hz] using h
        have hval : (y ()).val≠0 := fun hz => hne (Fin.ext hz)
        omega
      · intro h
        subst y
        decide
    unfold frequency
    rw [hx,card_singleton,input_card]
    norm_num [sizes,n]

theorem actual_expected_presence (p a : ℝ) :
    ∑ k,sharpMass p a k*frequency (family k) () = p := by
  have h : (univ : Finset Kind)={Kind.empty,Kind.full,Kind.flexible} := by ext k; cases k <;> decide
  rw [h]
  simp [sharpMass,presence_frequency]
  ring

end
end FranklV10SharpFamily
#print axioms FranklV10SharpFamily.family_join
#print axioms FranklV10SharpFamily.actual_expected_presence
