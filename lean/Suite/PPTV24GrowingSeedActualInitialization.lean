import Suite.PPTV24GrowingSeedActualFullSpark
import Suite.PPTV24GrowingSeedNormalizedInitial
import Suite.PPTV24GrowingSeedAliceCoefficients
import Suite.PPTV24GrowingSeedInitialRedundantCount
namespace LeanSuite.PPTSlot
open Set
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
set_option maxHeartbeats 2200000

theorem seed_prodVec_two_smul {A B : Type} (a : A→ℂ) (b : B→ℂ) (r s : ℂ) :
    prodVec (r•a) (s•b)=(r*s)•prodVec a b := by
  funext p
  simp only [prodVec,Pi.smul_apply,smul_eq_mul]
  ring

def seedInitialTestData (B : Type) [Fintype B] [LinearOrder B] (q : ℕ) (d : B→ℝ) : Prop :=
    let x := seedCanonicalAnchor
    ∃ s : B→ℝ, ∃ h : ℝ, 0<h ∧
      let R := (Fintype.card B:ℂ)⁻¹ • growingSeedGram d (growingSeedQ d s h) h s
      R.PosSemidef ∧ ptLabel R=R ∧ ptWord R=R ∧ form (marginalL R) x x=1 ∧
      ∃ b : Sym2 B→B→ℂ, ∃ u : (Fin 3↪Sym2 B)→Fin 3→Fin 3→ℂ,
        (∀ j,star (b j)=b j ∧ b j≠0) ∧
        (∀ T, (∀ j,star (u T j)=u T j) ∧ (∑ j,u T j)=x ∧
          ∀ j (t : ℂ),R*ᵥprodVec (u T j) (t•b (T j))=0) ∧
        ∀ (W : Type) [Fintype W],Fintype.card W≤q → ∀ w : W→B→ℂ, (∀ k,w k≠0) →
          ∃ T : Fin 3↪Sym2 B,∀ j k,star (w k) ⬝ᵥ b (T j)≠0

theorem seed_source_redundant_initial_test_data_generic {B : Type} [Fintype B] [LinearOrder B] [Nonempty B]
    (q : ℕ) (d : B→ℝ) (dp : ∀ k,0<d k) (di : Function.Injective d) (a : Fin 3↪B)
    (enough : q*(Fintype.card B-1)+3≤Fintype.card (Sym2 B)) : seedInitialTestData B q d := by
  unfold seedInitialTestData
  classical
  dsimp only
  let x := seedCanonicalAnchor
  have xR : star x=x := by funext k; simp [x,seedCanonicalAnchor,Pi.star_apply,Pi.single_apply]
  obtain ⟨s,h,hp,ps,pt1,pt2,Y,yr,xa,xb⟩ := seed_source_growing_real_full_spark d dp di a
  let R := (Fintype.card B:ℂ)⁻¹ • growingSeedGram d (growingSeedQ d s h) h s
  let b (k : Sym2 B) := (Y k).2.2.2
  obtain ⟨RP,PL,PW,ax,kn⟩ := seed_normalize_initial_ppt_anchor d s (growingSeedQ d s h) h ps pt2 pt1
  have eq (T : Fin 3↪Sym2 B) := seed_alice_triple_exact_real_rescale Y (fun k=>(yr k).1) T (xa T) x xR
  choose c cr cx using eq
  let A (k : Sym2 B) := growingSeedChart (Y k).2.1 (Y k).2.2.1
  let u (T : Fin 3↪Sym2 B) (j : Fin 3) := c T j • A (T j)
  have aR (k : Sym2 B) : star (A k)=A k := by
    have z : star (Y k).2.1=(Y k).2.1 := congrArg (fun y : ℂ × ℂ × ℂ × (B→ℂ)=>y.2.1) (yr k).1
    have t : star (Y k).2.2.1=(Y k).2.2.1 := congrArg (fun y : ℂ × ℂ × ℂ × (B→ℂ)=>y.2.2.1) (yr k).1
    funext i
    fin_cases i
    · exact z
    · exact t
    · exact star_one _
  refine ⟨s,h,hp,RP,PL,PW,ax,b,u,?_,?_,?_⟩
  · intro k
    exact ⟨congrArg (fun y : ℂ × ℂ × ℂ × (B→ℂ)=>y.2.2.2) (yr k).1,(yr k).2.1⟩
  · intro T
    refine ⟨?_,cx T,?_⟩
    · intro j
      change star (c T j • A (T j))=_
      rw [star_smul,aR]
      exact congrArg (fun k : ℂ=>k • A (T j)) (congrFun (cr T) j)
    · intro j t
      change R*ᵥprodVec (c T j • A (T j)) (t•b (T j))=0
      rw [seed_prodVec_two_smul,Matrix.mulVec_smul,(kn _).mpr (yr (T j)).2.2,smul_zero]
  · intro W _ n w wn
    have card : Fintype.card W*(Fintype.card B-1)+3≤Fintype.card (Sym2 B) :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ n) _).trans enough
    obtain ⟨T,Tc,act⟩ := seed_full_spark_bob_actual_triple Y xb w wn card
    let e : Fin 3 ≃ ↑T := Fintype.equivOfCardEq (by simpa using Tc.symm)
    let f : Fin 3↪Sym2 B := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    exact ⟨f,fun j k=>act (f j) (e j).2 k⟩

theorem seed_source_redundant_initial_test_data (q : ℕ) :
    seedInitialTestData (Fin (2*q+3)) q (fun k=>2^k.val) := by
  letI : Nonempty (Fin (2*q+3)) := ⟨⟨0,by omega⟩⟩
  let d : Fin (2*q+3)→ℝ := fun j=>2^j.val
  have dp (j : Fin (2*q+3)) : 0<d j := pow_pos (by norm_num) _
  exact seed_source_redundant_initial_test_data_generic (B:=Fin (2*q+3)) q d dp
    (geometric_seed_rates_injective (2*q+3)) (Fin.castLEEmb (by omega)) (seed_initial_redundant_count q)

#print axioms seed_source_redundant_initial_test_data_generic
#print axioms seed_source_redundant_initial_test_data
end
end LeanSuite.PPTSlot

