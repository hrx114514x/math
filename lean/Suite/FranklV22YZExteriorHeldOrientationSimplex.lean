import Suite.FranklV22YZExteriorHeldOrientationOneLargeSign
import Suite.FranklV22YZExteriorHeldOrientationBoundary
import Suite.FranklV22YZExteriorHeldOrientationInterior
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FranklV22YZExteriorHistoricalSeed
open Finset Real Set Filter FranklV22YZEndpointGibbs
open scoped BigOperators Topology
open Classical

set_option maxHeartbeats 1400000 in
theorem held_orientation_87d9_one_site (k : ℕ) (K : k=4∨k=8)
    (input : Fin k→ℝ) (N0 : ∀ i, 0 ≤ input i) (N1 : ∑ i,input i=1) :
    (∑ i,FranklV22YZEarlyCountCurvature.KL (input i) (1/(k:ℝ))) ≤
      heldOrientationExponent k * KL input (fun _=>1/(k:ℝ)) := by
  let q := heldOrientationExponent k
  let f := heldOrientationPhi q
  let S := Set.Icc (0 : Fin k→ℝ) (1 : Fin k→ℝ) ∩ {x | ∑ i,x i=1}
  let obj := fun x : Fin k→ℝ=>∑ i,f (x i)
  have K0 : 1<k := by omega
  have Cont : Continuous f := by
    unfold f heldOrientationPhi
    have A : Continuous (fun x : ℝ=>(q-1)*(x*log x)) := continuous_const.mul continuous_mul_log
    have B : Continuous (fun x : ℝ=>(1-x)*log (1-x)) :=
      continuous_mul_log.comp (continuous_const.sub continuous_id)
    convert A.sub B using 1
    funext x
    ring
  have C : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq (continuous_finset_sum _ (fun i _=>continuous_apply i)) continuous_const)
  have Ns : input∈S := by
    refine ⟨⟨N0,?_⟩,N1⟩
    intro i
    exact (single_le_sum (fun j _=>N0 j) (mem_univ i)).trans_eq N1
  have co : Continuous obj := continuous_finset_sum _ (fun i _=>Cont.comp (continuous_apply i))
  obtain ⟨x,X,Min⟩ := C.exists_isMinOn ⟨input,Ns⟩ co.continuousOn
  have X0 (i) : 0≤x i := X.1.1 i
  have X1 (i) : x i≤1 := X.1.2 i
  have XS : ∑ i,x i=1 := X.2
  have Q := actual_held_orientation_source_exponent_range k K
  change (k:ℝ)/((k:ℝ)-1)<q ∧ q<2 at Q
  have Q1 : 1<q := by
    have F : 0<(k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast K0)
    exact (by rw [lt_div_iff₀ F]; linarith : 1<(k:ℝ)/((k:ℝ)-1)).trans Q.1
  have pairBound (i l : Fin k) (NE : i≠l) (t : ℝ)
      (I : x i+t∈Icc (0:ℝ) 1) (L : x l-t∈Icc (0:ℝ) 1) :
      f (x i)+f (x l)≤f (x i+t)+f (x l-t) := by
    let y := Function.update (Function.update x i (x i+t)) l (x l-t)
    have O (v : Fin k) (I : v≠i) (L : v≠l) : y v=x v := by simp [y,I,L]
    have YI : y i=x i+t := by simp [y,NE]
    have YL : y l=x l-t := by simp [y]
    let rem := (univ.erase i).erase l
    have Mem : l∈(univ : Finset (Fin k)).erase i := by simp [NE.symm]
    have W (g : Fin k→ℝ) : (∑ v,g v)=(∑ v∈rem,g v)+g l+g i := by
      unfold rem
      rw [sum_erase_add _ g Mem,sum_erase_add _ g (mem_univ i)]
    have Vsum : (∑ v∈rem,y v)=(∑ v∈rem,x v) :=
      sum_congr rfl (fun v V=>O v (mem_erase.mp (mem_erase.mp V).2).1 (mem_erase.mp V).1)
    have Y : y∈S := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro v
        by_cases V : v=i
        · subst v; exact (show 0≤y i by rw [YI]; exact I.1)
        · by_cases W : v=l
          · subst v; exact (show 0≤y l by rw [YL]; exact L.1)
          · exact (O v V W).symm ▸ X0 v
      · intro v
        by_cases V : v=i
        · subst v; exact (show y i≤1 by rw [YI]; exact I.2)
        · by_cases W : v=l
          · subst v; exact (show y l≤1 by rw [YL]; exact L.2)
          · exact (O v V W).symm ▸ X1 v
      · change ∑ v,y v=1
        rw [W y,Vsum,YI,YL]
        have Sx := W x
        rw [XS] at Sx
        linarith only [Sx]
    have M := Min Y
    change (∑ v,f (x v))≤∑ v,f (y v) at M
    have Eq : (∑ v∈rem,f (y v))=(∑ v∈rem,f (x v)) :=
      sum_congr rfl (fun v V=>congrArg f (O v (mem_erase.mp (mem_erase.mp V).2).1 (mem_erase.mp V).1))
    rw [W (fun v=>f (x v)),W (fun v=>f (y v)),Eq,YI,YL] at M
    linarith only [M]
  have vertex (i : Fin k) (I : x i=1) : 0≤obj x := by
    unfold obj
    apply sum_nonneg
    intro l _
    by_cases E : l=i
    · subst l
      simp [f,I,heldOrientationPhi]
    · have B : x l=0 := by
        have N : x l≤∑ j∈(univ : Finset (Fin k)).erase i,x j :=
          single_le_sum (fun j _=>X0 j) (by simp [E])
        have Z := sum_erase_add (univ : Finset (Fin k)) x (mem_univ i)
        rw [XS,I] at Z
        linarith only [Z,N,X0 l]
      simp [f,B,heldOrientationPhi]
  have O : 0≤obj x := by
    by_cases Hobj : 0≤obj x
    · exact Hobj
    exfalso
    have Xlt (i) : x i<1 := lt_of_le_of_ne (X1 i) (fun H=>Hobj (vertex i H))
    have Xpos (i) : 0<x i := by
      by_contra! Not
      have Z : x i=0 := le_antisymm Not (X0 i)
      have A : ∃ l,0<x l := by
        by_contra! H
        have T : ∑ l,x l=0 := sum_eq_zero (fun l _=>le_antisymm (H l) (X0 l))
        rw [XS] at T
        norm_num at T
      obtain ⟨l,L⟩ := A
      have NE : i≠l := fun H=>by subst l; linarith only [Z,L]
      obtain ⟨t,T,LT⟩ := actual_held_boundary_transfer q (x l) Q1 ⟨L,Xlt l⟩
      have W := pairBound i l NE t (by simpa [Z] using (show t∈Icc (0:ℝ) 1 from ⟨T.1.le,T.2.le.trans (X1 l)⟩))
        (by exact ⟨by linarith [T.2],by linarith [Xlt l,T.1]⟩)
      have F : f (x i)=0 := by simp [f,Z,heldOrientationPhi]
      rw [F,Z,zero_add,zero_add] at W
      exact (not_lt_of_ge W) LT
    have Local (i l) (NE : i≠l) :
        IsLocalMin (fun t=>f (x i+t)+f (x l-t)) 0 := by
      have E (u : ℝ) (U : u∈Ioo (0:ℝ) 1) :
          ∀ᶠ t in 𝓝 (0:ℝ), u+t∈Ioo (0:ℝ) 1 :=
        ((continuous_const.add continuous_id).continuousAt).eventually (isOpen_Ioo.mem_nhds (by simpa using U))
      have E' (u : ℝ) (U : u∈Ioo (0:ℝ) 1) :
          ∀ᶠ t in 𝓝 (0:ℝ), u-t∈Ioo (0:ℝ) 1 :=
        ((continuous_const.sub continuous_id).continuousAt).eventually (isOpen_Ioo.mem_nhds (by simpa using U))
      filter_upwards [E (x i) ⟨Xpos i,Xlt i⟩,E' (x l) ⟨Xpos l,Xlt l⟩] with t I L
      simpa only [add_zero,sub_zero] using pairBound i l NE t ⟨I.1.le,I.2.le⟩ ⟨L.1.le,L.2.le⟩
    have ne_empty : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
    obtain ⟨m,_,Max⟩ := exists_max_image univ x ne_empty
    have Max' (i) : x i≤x m := Max i (mem_univ i)
    have Small (i) (NE : i≠m) : x i≤heldPhiTurn q := by
      by_contra! H
      exact (held_two_large_not_locally_minimal q (x i) (x m) Q1 ⟨Xpos i,Xlt i⟩ ⟨Xpos m,Xlt m⟩
        H (H.trans_le (Max' i))) (Local i m NE)
    have Undo : (univ.erase m : Finset (Fin k)).Nonempty := by
      have C : 0<(univ.erase m : Finset (Fin k)).card := by simp [Finset.card_erase_of_mem (mem_univ m)]; omega
      exact card_pos.mp C
    obtain ⟨l,L⟩ := Undo
    have L' : l≠m := (mem_erase.mp L).1
    have Equal (i : Fin k) (NE : i≠m) : x i=x l := by
      by_cases Z : i=l
      · rw [Z]
      · have V := held_interior_pair_stationary q (x i) (x l) ⟨Xpos i,Xlt i⟩ ⟨Xpos l,Xlt l⟩ (Local i l Z)
        exact (held_phi_strict_slope_left q Q1).injOn ⟨Xpos i,Small i NE⟩ ⟨Xpos l,Small l L'⟩ V
    have Con (g : ℝ→ℝ) :
        (∑ i,g (x i))=g (x m)+(k-1:ℝ)*g (x l) := by
      have W : (∑ i∈univ.erase m,g (x i))=∑ _ ∈univ.erase m,g (x l) :=
        sum_congr rfl (fun i I=>congrArg g (Equal i (mem_erase.mp I).1))
      rw [←sum_erase_add univ _ (mem_univ m),W]
      simp [Finset.card_erase_of_mem (mem_univ m),Nat.cast_sub (show 1≤k by omega)]
      ring
    have Bal := Con id
    simp only [id_eq,XS] at Bal
    have N : (k:ℝ)-1≠0 := (sub_pos.mpr (by exact_mod_cast K0 : (1:ℝ)<(k:ℝ))).ne'
    have V : x l=(1-x m)/((k:ℝ)-1) := (eq_div_iff N).2 (by linarith only [Bal])
    have Xm : 1/(k:ℝ)≤x m := by
      have P : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
      apply (div_le_iff₀ P).2
      have E := sum_le_sum (s:=(univ : Finset (Fin k))) (fun i _=>Max' i)
      simpa [XS,mul_comm] using E
    have J := actual_held_one_large_nonnegative k K (x m) ⟨Xm,X1 m⟩
    exact Hobj (by
      unfold obj
      rw [Con f,V]
      exact J)
  have Z := held_orientation_simplex_deficit (A:=Fin k) (by simpa using K0) input N1
  have B : 0≤obj input := O.trans (Min Ns)
  dsimp only at Z
  rw [Fintype.card_fin] at Z
  apply sub_nonneg.mp
  rw [Z]
  simpa [obj,q,f] using B

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.held_orientation_87d9_one_site
