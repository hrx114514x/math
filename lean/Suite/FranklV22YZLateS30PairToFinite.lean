import Suite.FranklV22YZLateSizeBiasedTwoPoint
import Suite.FranklV22YZLateOuterPairBoxes

namespace FranklV22YZLateS30PairToFinite
open Real Set Finset
open FranklV22YZEarlyTangent (A0)
open FranklV22ShiftExtremeSupport (meanSimplex)
open FranklV22YZLateSizeBiasedTwoPoint (normalizedObjective true_S29_two_atom_reduction)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateTwoRootPrice (twoBranch)

noncomputable def siteLinear (γ m k τ δ β η x : ℝ) :=
  γ*twoBranch (x/m) (A0 (x*x)-k) τ 0.09 δ m-β*A0 x+η*m/x

/-- Feed the literal fitted comparison, not an assumed per-cell bound, into the checked
S29 reduction. No physical constraint on the minimizing two-atom law is needed:
its price was already paid in the linear objective before minimizing. -/
theorem fitted_pairs_imply_finite_paid {I : Type*} [Fintype I] [DecidableEq I]
    (a γ m k τ δ β η extra q : ℝ) (x p : I→ℝ)
    (A : 0≤a) (X : ∀ i,x i∈Ioc (0:ℝ) 1)
    (P : p∈meanSimplex (fun i=>A0 (x i)) (A0 q))
    (H : ∀ {u v w : ℝ}, 0<u → u≤v → v≤1 → w∈Icc (0:ℝ) 1 →
      w*A0 u+(1-w)*A0 v=A0 q → 0<twoAtoms a γ m k τ δ β η extra u v w) :
    0<γ*(k-τ^2)-extra-η+
      normalizedObjective a x (fun i=>siteLinear γ m k τ δ β η (x i)) p := by
  classical
  let L := fun i=>siteLinear γ m k τ δ β η (x i)
  let K := γ*(k-τ^2)-extra-η
  change 0<K+normalizedObjective a x L p
  obtain ⟨r,R,RC,RL⟩ := true_S29_two_atom_reduction a (A0 q) x L p A X P
  have RP : ∀ i,0≤r i := R.1
  have R1 : ∑ i,r i=1 := R.2.1
  have RF : ∑ i,r i*A0 (x i)=A0 q := R.2.2
  let S := univ.filter (fun i=>0<r i)
  have nz (i : I) (hi : i∉S) : r i=0 := by
    apply le_antisymm _ (RP i)
    exact le_of_not_gt (fun Z=>hi (mem_filter.mpr ⟨mem_univ _,Z⟩))
  have restrict (f : I→ℝ) : (∑ i,r i*f i)=∑ i∈S,r i*f i := by
    symm
    apply sum_subset (subset_univ S)
    intro i hi h
    rw [nz i h,zero_mul]
  have R1' : ∑ i∈S,r i=1 := by
    have E := restrict (fun _=>1)
    simpa only [mul_one,R1] using E.symm
  have RF' : ∑ i∈S,r i*A0 (x i)=A0 q := (restrict (fun i=>A0 (x i))).symm.trans RF
  have RI' : (∑ i,∑ j,r i*r j*A0 (x i*x j)) =
      ∑ i∈S,∑ j∈S,r i*r j*A0 (x i*x j) := by
    calc
      _ = ∑ i,r i*(∑ j,r j*A0 (x i*x j)) := by
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = ∑ i∈S,r i*(∑ j,r j*A0 (x i*x j)) := restrict _
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [restrict (fun j=>A0 (x i*x j)),mul_sum]
        apply sum_congr rfl
        intro j _
        ring
  have SB : S.card≤2 := RC
  have SN : S.Nonempty := by
    by_contra Hs
    have Eq : S=∅ := Finset.not_nonempty_iff_eq_empty.mp Hs
    rw [Eq] at R1'
    norm_num at R1'
  have Rpos : 0<K+normalizedObjective a x L r := by
    unfold normalizedObjective
    rw [RI',restrict L]
    by_cases C1 : S.card=1
    · obtain ⟨i,Eq⟩ := Finset.card_eq_one.mp C1
      have Wi : r i=1 := by simpa only [Eq,sum_singleton] using R1'
      have F : A0 (x i)=A0 q := by simpa only [Eq,sum_singleton,Wi,one_mul] using RF'
      have T := H (u:=x i) (v:=x i) (w:=1) (X i).1 le_rfl (X i).2
        ⟨by norm_num,le_rfl⟩ (by simpa using F)
      have Eqv : K + (a*∑ j∈S,∑ l∈S,r j*r l*A0 (x j*x l) + ∑ j∈S,r j*L j)
          = twoAtoms a γ m k τ δ β η extra (x i) (x i) 1 := by
        simp only [Eq,sum_singleton,Wi]
        unfold K L siteLinear twoAtoms
        ring
      rw [Eqv]
      exact T
    · have C2 : S.card=2 := by
        have Cp := Finset.card_pos.mpr SN
        omega
      obtain ⟨i,j,N,Eq⟩ := Finset.card_eq_two.mp C2
      have Go (i j : I) (N : i≠j) (Eq : S={i,j}) (O : x i≤x j) :
          0<K+(a*∑ a0∈S,∑ b0∈S,r a0*r b0*A0 (x a0*x b0)+∑ a0∈S,r a0*L a0) := by
        have S1 : r i+r j=1 := by simpa only [Eq,sum_pair N] using R1'
        have Wj : r j=1-r i := by linarith only [S1]
        have W : r i∈Icc (0:ℝ) 1 := ⟨RP i,by linarith only [S1,RP j]⟩
        have Fi : r i*A0 (x i)+(1-r i)*A0 (x j)=A0 q := by
          simpa only [Eq,sum_pair N,Wj] using RF'
        have T := H (X i).1 O (X j).2 W Fi
        have Eqv : K+(a*∑ a0∈S,∑ b0∈S,r a0*r b0*A0 (x a0*x b0)+∑ a0∈S,r a0*L a0)
            = twoAtoms a γ m k τ δ β η extra (x i) (x j) (r i) := by
          simp only [Eq,sum_pair N,Wj,show x j*x i=x i*x j by ring]
          unfold K L siteLinear twoAtoms
          ring
        rw [Eqv]
        exact T
      rcases le_total (x i) (x j) with O|O
      · exact Go i j N Eq O
      · exact Go j i N.symm (Eq.trans (by ext l; simp [or_comm])) O
  exact Rpos.trans_le (add_le_add_left (RL p P) K)

end FranklV22YZLateS30PairToFinite
#print axioms FranklV22YZLateS30PairToFinite.fitted_pairs_imply_finite_paid

