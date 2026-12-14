import Suite.FranklV22YZExteriorActualS5ReceiptMI
import Lean

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZLateS30LiteralPrefix
open FranklV22YZReceiptFuture (pair mi literalPre literalWord face actual_paired_receipt)
open scoped BigOperators
open Classical
variable {S C D B T A : Type*} [Fintype S] [Fintype C] [Fintype D] [Fintype B] [Fintype T] [Fintype A]
    [DecidableEq C] [DecidableEq D] [DecidableEq B] [DecidableEq T]

theorem mi_same_condition_data (p : S→ℝ) (p0 : ∀ x,0≤p x) (b : S→B) (r : S→T)
    (c : S→C) (d : S→D)
    (Hc : ∃ f : C→D,d=f ∘ c) (Hd : ∃ g : D→C,c=g ∘ d) :
    mi p b r c=mi p b r d := by
  unfold mi
  rw [conditional_category_relabel p p0 b c d Hc Hd]
  obtain ⟨f,F⟩ := Hc
  obtain ⟨g,G⟩ := Hd
  congr 1
  apply conditional_category_relabel p p0
  · exact ⟨fun z=>(f z.1,z.2),by rw [F]; rfl⟩
  · exact ⟨fun z=>(g z.1,z.2),by rw [G]; rfl⟩

open Lean Meta Elab Tactic in
/-- Build a typed proof application with exactly the finite and decidable
instances already present in both sides of the goal. -/
elab "exact_mi_relabel " h:term : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnf (← instantiateMVars (← g.getType))
  let t := t.consumeMData
  unless t.isAppOfArity ``Eq 3 do throwError "expected an equality, found {t}" 
  let l := t.getAppArgs[1]!.consumeMData
  let r := t.getAppArgs[2]!.consumeMData
  unless l.isAppOfArity ``FranklV22YZReceiptFuture.mi 15 &&
      r.isAppOfArity ``FranklV22YZReceiptFuture.mi 15 do
    throwError "expected two mutual information expressions, got {l} and {r}"
  let a := l.getAppArgs
  let b := r.getAppArgs
  let q ← Term.elabTerm h none
  let f ← mkConstWithFreshMVarLevels ``mi_same_condition_data
  let e := mkAppN f #[a[0]!,a[2]!,b[2]!,a[1]!,a[3]!,
    a[4]!,a[6]!,b[6]!,a[5]!,a[7]!,a[9]!,b[9]!,a[8]!,a[10]!,
    a[11]!,q,a[12]!,a[13]!,a[14]!,b[14]!]
  let ty ← inferType e
  let (mvars, _, result) ← forallMetaTelescope ty
  unless (← isDefEq result t) do throwError "relabeling conclusion does not match"
  g.assign (mkAppN e mvars)
  replaceMainGoal (mvars.toList.map fun m => m.mvarId!)

def actualArmPre {M N : ℕ} (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : ℕ) (a : A) :
    (Fin M→Bool) × (Fin N→Option Bool) :=
  (H a,fun j=>if j.val < i then some (X a j) else none)

noncomputable def actualNuAt {M N : ℕ} (p : A→ℝ)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : ℕ) : ℝ :=
  if h : i < N then physicalν p (actualArmPre H X i) H X d ⟨i,h⟩ else 0

set_option maxHeartbeats 240000 in
theorem actual_nu_at_is_telescope_term {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : ℕ) (I : i < N) :
    let w : A×A→ℝ := fun a=>p a.1*p a.2
    let hi := fun a : A×A=>(H a.1,H a.2)
    let bits := fun j (a : A×A)=>(X a.1 j,X a.2 j)
    let b := literalWord N i bits
    let t := fun a=>face (b a)
    let pre := literalPre N i hi bits
    actualNuAt p H X d i=mi w b (finiteReceipt H X) (pair pre t) := by
  dsimp only
  unfold actualNuAt
  rw [dif_pos I]
  let ii : Fin N := ⟨i,I⟩
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let R := finiteReceipt H X
  let W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  let pre := actualArmPre H X i
  let hi := fun a : A×A=>(H a.1,H a.2)
  let bits := fun j (a : A×A)=>(X a.1 j,X a.2 j)
  let b := literalWord N i bits
  let t := fun a=>face (b a)
  let close := literalPre N i hi bits
  let base := fun z : A×A=>((R z).1,pre z.1,pre z.2)
  let nb := fun z : A×A=>(X z.1 ii,X z.2 ii)
  let T := fun z : A×A=>(R z).2 ii
  have enc : ∀ a,(pre a).1=H a := fun a=>rfl
  have PP := physical_nu_eq_original_conditional_mi p p0 p1 pre H X d ii Prod.fst enc
  have Nb : nb=b := by funext z; simp [nb,b,bits,literalWord,I,ii]
  have Bt : T=t := by funext z; simp [T,t,R,b,bits,literalWord,I,ii,face,finiteReceipt]
  calc
    _ = _ := PP
    _ = _ := ?_
  dsimp only
  have NW : literalWord N i (fun j (a : A×A)=>(X a.1 j,X a.2 j)) =
      (fun z : A×A=>(X z.1 ii,X z.2 ii)) := Nb.symm
  rw [NW]
  have ET : (fun a : A×A=>face (X a.1 ii,X a.2 ii))=(fun z : A×A=>(finiteReceipt H X z).2 ii) := rfl
  rw [ET]

  let f := fun
    (z : ((Fin M→Fin 3)×((Fin M→Bool)×(Fin N→Option Bool))×((Fin M→Bool)×(Fin N→Option Bool)))×Bool) =>
      (((z.1.2.1.1,z.1.2.2.1),fun j=>Option.map₂ Prod.mk (z.1.2.1.2 j) (z.1.2.2.2 j)),z.2)
  let g := fun (z : (((Fin M→Bool)×(Fin M→Bool))×(Fin N→Option (Bool×Bool)))×Bool) =>
      ((countPrefix z.1.1.1 z.1.1.2,(z.1.1.1,fun j=>(z.1.2 j).map Prod.fst),
          (z.1.1.2,fun j=>(z.1.2 j).map Prod.snd)),z.2)
  exact_mi_relabel W0
  · refine ⟨f,?_⟩
    funext z
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext j
        by_cases J : j.val < i <;> simp [f,close,pair,base,pre,actualArmPre,literalPre,J,bits]
    · rfl
  · refine ⟨g,?_⟩
    funext z
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · apply Prod.ext
          · rfl
          · funext j
            by_cases J : j.val < i <;> simp [g,close,pair,base,pre,actualArmPre,literalPre,J,bits]
        · apply Prod.ext
          · rfl
          · funext j
            by_cases J : j.val < i <;> simp [g,close,pair,base,pre,actualArmPre,literalPre,J,bits]
    · rfl

theorem same_mi_condition_dec_irrel {Ω B C D : Type*}
    [fΩ : Fintype Ω] [fB : Fintype B] [fC : Fintype C] [fD : Fintype D]
    [dB : DecidableEq B] [dD : DecidableEq D] (dC eC : DecidableEq C)
    (p : Ω→ℝ) (b : Ω→B) (r : Ω→D) (c : Ω→C) :
    @mi Ω B C D fΩ fB fC fD dB dC dD p b r c =
      @mi Ω B C D fΩ fB fC fD dB eC dD p b r c := by
  rw [Subsingleton.elim dC eC]

set_option maxHeartbeats 240000 in
theorem actual_S5_original_nu_telescope {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) :
    let w : A×A→ℝ := fun a=>p a.1*p a.2
    let hi := fun a : A×A=>(H a.1,H a.2)
    let bits := fun j (a : A×A)=>(X a.1 j,X a.2 j)
    let K := fun a : A×A=>countPrefix (H a.1) (H a.2)
    let Z := fun a : A×A=>fun j=>face (bits j a)
    let b := fun i=>literalWord N i bits
    let t := fun i a=>face (b i a)
    let pre := fun i=>literalPre N i hi bits
    (∑ i∈range N,actualNuAt p H X d i)=
      (FranklV22YZReceiptFuture.cond w Z K -
        ∑ i∈range N,FranklV22YZReceiptFuture.cond w (t i) (pre i))-
      mi w Z (pre 0) K := by
  dsimp only
  let w : A×A→ℝ := fun a=>p a.1*p a.2
  let hi := fun a : A×A=>(H a.1,H a.2)
  let bits := fun j (a : A×A)=>(X a.1 j,X a.2 j)
  have T := actual_paired_receipt N w (fun a=>mul_nonneg (p0 _) (p0 _)) hi
    (fun a=>countPrefix a.1 a.2) bits
  dsimp only at T
  calc
    _ = _ := ?_
    _ = _ := T
  apply sum_congr rfl
  intro i I
  have Q := actual_nu_at_is_telescope_term p p0 p1 H X d i (mem_range.mp I)
  dsimp only at Q
  calc
    _ = _ := Q
    _ = _ := ?_
  exact @same_mi_condition_dec_irrel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.actual_S5_original_nu_telescope
