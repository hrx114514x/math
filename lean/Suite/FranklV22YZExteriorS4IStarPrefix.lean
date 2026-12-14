import Suite.FranklV22YZExteriorS4IStarChain

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {Ω A B R J : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype R] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq R] [DecidableEq J]

theorem conditionally_relabelled_entropy {S : Type*} [Fintype S] [DecidableEq S]
    (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (x : Ω→B) (r : Ω→R) (s : Ω→S)
    (f : R→S) (g : S→R) (F : s=f ∘ r) (G : r=g ∘ s) :
    hc p x r=hc p x s := by
  unfold FranklV22YZReceiptFuture.cond
  have Z : hObs p (pair r x)=hObs p (pair s x) :=
    det_relabel_equal p p0 _ _
      ⟨fun w=>(f w.1,w.2),by rw [F]; rfl⟩
      ⟨fun w=>(g w.1,w.2),by rw [G]; rfl⟩
  rw [Z,det_relabel_equal p p0 _ _ ⟨f,F⟩ ⟨g,G⟩]

theorem cond_add_redundant (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (x : Ω→B) (r : Ω→R) (a : Ω→A) (f : A→R) (E : r=f ∘ a) :
    hc p x (pair r a)=hc p x a :=
  conditionally_relabelled_entropy p p0 x _ _ Prod.snd (fun a=>(f a,a)) rfl (by rw [E]; rfl)

theorem conditional_entropy_information_symmetry (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (r : Ω→R) (a : Ω→A) (t : Ω→B) :
    hc p a r-hc p a (pair r t)=hc p t r-hc p t (pair r a) := by
  have T : hc p (pair a t) r=hc p (pair t a) r := by
    unfold FranklV22YZReceiptFuture.cond
    rw [det_relabel_equal p p0 (pair r (pair a t)) (pair r (pair t a))
      ⟨fun w=>(w.1,w.2.swap),rfl⟩ ⟨fun w=>(w.1,w.2.swap),rfl⟩]
  rw [conditional_entropy_pair_chain p p0,conditional_entropy_pair_chain p p0] at T
  linarith only [T]

/-- Literal S1 (6) prefix telescope, at the exact current record and the
same next shared bit, with the terminal conditional product represented by
its zero total correlation. -/
theorem actual_S1_prefix_z_budget (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (n : ℕ)
    (a : ℕ→Ω→J→A) (r : ℕ→Ω→R) (t : ℕ→Ω→B) (j0 : J)
    (f : ℕ→J→A→R) (Decode : ∀ i<n,∀ j,r i=f i j ∘ (fun z=>a i z j))
    (Append : ∀ i<n,∃ f : R×B→R,r (i+1)=f ∘ pair (r i) (t i))
    (Recover : ∀ i<n,∃ g : R→R×B,pair (r i) (t i)=g ∘ r (i+1))
    (Exchange : ∀ i<n,∀ j,hc p (t i) (fun z=>a i z j)=hc p (t i) (fun z=>a i z j0))
    (Terminal : conditionalTC p (a n) (r n)=0) :
    let L := ∑ i∈range n,hc p (t i) (fun z=>a i z j0)
    let lam := (hObs p (r n)-hObs p (r 0))-L
    let Γ := conditionalTC p (a 0) (r 0)
    let Jpre := ∑ i∈range n,(conditionalTC p (a (i+1)) (r (i+1))-conditionalTC p (a i) (r (i+1)))
    (∑ i∈range n,(hc p (t i) (fun z=>a i z j0)-hc p (t i) (a i))) =
      ((Fintype.card J:ℝ)-1)*lam-Γ-Jpre := by
  dsimp only
  let L := ∑ i∈range n,hc p (t i) (fun z=>a i z j0)
  let Full := ∑ i∈range n,hc p (t i) (a i)
  let C := fun i=>conditionalTC p (a i) (r i)
  let Pre := ∑ i∈range n,(C (i+1)-conditionalTC p (a i) (r (i+1)))
  let Base := ∑ i∈range n,hc p (t i) (r i)
  let j : ℝ := Fintype.card J
  have chain : Base=hObs p (r n)-hObs p (r 0) :=
    finite_chain_of_recoverable_prefixes p p0 n r t Append Recover
  have Q (i : ℕ) (I : i<n) :
      hc p (t i) (r i)-hc p (t i) (a i) =
      j*(hc p (t i) (r i)-hc p (t i) (fun z=>a i z j0))-
        C i+conditionalTC p (a i) (r (i+1)) := by
    obtain ⟨F,FF⟩ := Append i I
    obtain ⟨G,GG⟩ := Recover i I
    have R (x : Ω→A) : hc p x (pair (r i) (t i))=hc p x (r (i+1)) :=
      conditionally_relabelled_entropy p p0 x _ _ F G FF GG
    have Rall : hc p (a i) (pair (r i) (t i))=hc p (a i) (r (i+1)) :=
      conditionally_relabelled_entropy p p0 (a i) _ _ F G FF GG
    have G0 (b : J) :
        hc p (fun z=>a i z b) (r i)-hc p (fun z=>a i z b) (r (i+1)) =
          hc p (t i) (r i)-hc p (t i) (fun z=>a i z j0) := by
      rw [←R,conditional_entropy_information_symmetry p p0,cond_add_redundant p p0 _ _ _ _ (Decode i I b),
        Exchange i I b]
    have GF : hc p (a i) (r i)-hc p (a i) (r (i+1)) =
        hc p (t i) (r i)-hc p (t i) (a i) := by
      rw [←Rall,conditional_entropy_information_symmetry p p0]
      have X : r i=(fun a : J→A=>f i j0 (a j0)) ∘ a i := Decode i I j0
      rw [cond_add_redundant p p0 _ _ _ _ X]
    have W : (∑ b : J,(hc p (fun z=>a i z b) (r i)-hc p (fun z=>a i z b) (r (i+1)))) =
        ∑ _b : J,(hc p (t i) (r i)-hc p (t i) (fun z=>a i z j0)) :=
      sum_congr rfl (fun b _=>G0 b)
    rw [sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at W
    change _ = j * _ at W
    unfold C conditionalTC
    linarith only [W,GF]
  have Tel (f : ℕ→ℝ) (m : ℕ) : ∑ i∈range m,(f (i+1)-f i)=f m-f 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; ring
  have S : (∑ i∈range n,(hc p (t i) (r i)-hc p (t i) (a i))) =
      ∑ i∈range n,(j*(hc p (t i) (r i)-hc p (t i) (fun z=>a i z j0))-
        C i+conditionalTC p (a i) (r (i+1))) :=
    sum_congr rfl (fun i hi=>Q i (mem_range.mp hi))
  have E (i : ℕ) : j*(hc p (t i) (r i)-hc p (t i) (fun z=>a i z j0))-
        C i+conditionalTC p (a i) (r (i+1)) =
      j*(hc p (t i) (r i)-hc p (t i) (fun z=>a i z j0))+
          (C (i+1)-C i)-(C (i+1)-conditionalTC p (a i) (r (i+1))) := by ring
  simp_rw [E] at S
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_sub_distrib,Tel C n] at S
  change Base-Full=j*(Base-L)+(C n-C 0)-Pre at S
  have Z : C n=0 := Terminal
  rw [Z] at S
  rw [sum_sub_distrib]
  change L-Full=(j-1)*((hObs p (r n)-hObs p (r 0))-L)-C 0-Pre
  rw [←chain]
  linarith only [S]

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_S1_prefix_z_budget
