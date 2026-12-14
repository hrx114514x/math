import Suite.FranklV22YZExteriorS4IStarLikelihoodPhysical

namespace FranklV22YZExteriorHistoricalSeed
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre FranklV22YZExteriorS4IStar
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorS4ConditionalInfo
open FranklV22YZExteriorLiteralReceiptPriceBudget
open FranklV22YZLateS30RawPayments (countReceiptInfo)
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond

variable {Ω A B C D : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

theorem conditional_entropy_of_refinement_le (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (coarse : Ω→A) (fine : Ω→B) (f : B→A) (F : ∀ z,coarse z=f (fine z))
    (d : Ω) (cat : Ω→C) :
    hc p cat fine≤hc p cat coarse := by
  apply sub_nonneg.mp
  rw [←actual_nested_conditional_KL_entropy_gap p p0 p1 coarse fine f F d cat]
  unfold countReceiptInfo
  apply sum_nonneg
  intro b _
  have Z := (common_law_exact_factor p fine d p0 p1).1 b
  rcases eq_or_lt_of_le Z with Z|Z
  · rw [←Z,zero_mul]
  · exact mul_nonneg Z.le (actual_nested_category_kl_nonnegative p p0 p1 coarse fine f F d cat b Z)

theorem conditional_pair_information_swap (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (a : Ω→A) (b : Ω→B) (c : Ω→C) :
    hc p a c-hc p a (pair c b)=hc p b c-hc p b (pair c a) := by
  have E : hc p (pair a b) c=hc p (pair b a) c := by
    unfold FranklV22YZReceiptFuture.cond
    have D : hObs p (pair c (pair a b))=hObs p (pair c (pair b a)) :=
      det_relabel_equal p p0 _ _ ⟨fun z=>(z.1,z.2.swap),rfl⟩ ⟨fun z=>(z.1,z.2.swap),rfl⟩
    rw [D]
  rw [conditional_entropy_pair_chain p p0 a b c,
    conditional_entropy_pair_chain p p0 b a c] at E
  linarith only [E]

/-- Exact 6d43 source predecessor information bound. The complete seed is
read once in its physical order; at each step only its current singleton
law must be unchanged by retaining the rest of the seed. -/
theorem actual_held_seed_entropy_chain (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (d : Ω) (n : ℕ) (K : ℕ→Ω→A) (k : ℕ→Ω→B)
    (U : Ω→C) (u : ℕ→Ω→D)
    (E : ∀ i<n,∃ f : A×B→A,K (i+1)=f ∘ pair (K i) (k i))
    (Decode : ∀ i<n,∃ f : A→A×B,pair (K i) (k i)=f ∘ K (i+1))
    (Uread : ∀ i<n,∃ f : C→D,u i=f∘U)
    (Kempty : ∃ a,∀ z,K 0 z=a)
    (Seed : ∀ i<n,hc p (u i) (pair (K i) (k i))=hc p (u i) (K n)) :
    (∑ i∈range n,hc p (u i) (K i))≤hObs p U+(∑ i∈range n,hc p (u i) (K n))-hc p U (K n) := by
  classical
  let gain := fun i=>hc p (k i) (K i)-hc p (k i) (pair (K i) U)
  have Site (i : ℕ) (I : i<n) : hc p (u i) (K i)-hc p (u i) (K n)≤gain i := by
    obtain ⟨f,F⟩ := Uread i I
    have C := conditional_entropy_of_refinement_le p p0 p1 (pair (K i) (u i)) (pair (K i) U)
      (fun z=>(z.1,f z.2)) (fun z=>Prod.ext rfl (congrFun F z)) d (k i)
    rw [←Seed i I,conditional_pair_information_swap p p0 (u i) (k i) (K i)]
    unfold gain
    linarith only [C]
  have S := sum_le_sum (s:=range n) (fun i I=>Site i (mem_range.mp I))
  rw [sum_sub_distrib] at S
  have G : (∑ i∈range n,gain i)=hc p U (K 0)-hc p U (K n) := by
    trans ∑ i∈range n,(hc p U (K i)-hc p U (K (i+1)))
    · apply sum_congr rfl
      intro i I
      unfold gain
      rw [conditional_pair_information_swap p p0 (k i) U (K i)]
      obtain ⟨f,F⟩ := E i (mem_range.mp I)
      obtain ⟨g,G⟩ := Decode i (mem_range.mp I)
      rw [conditionally_relabelled_entropy p p0 U (pair (K i) (k i)) (K (i+1)) f g F G]
    let f := fun i=>hc p U (K i)
    change (∑ i∈range n,(f i-f (i+1)))=f 0-f n
    clear Site S gain Seed E Decode Uread
    induction n with
    | zero=> simp
    | succ n ih=>rw [sum_range_succ,ih]; ring
  obtain ⟨a,Ha⟩ := Kempty
  have R0 : hObs p (K 0)=0 := by
    have T : hObs p (K 0)=hObs p (fun _ : Ω=>()) :=
      det_relabel_equal p p0 _ _ ⟨fun _=>(),rfl⟩ ⟨fun _=>a,funext Ha⟩
    rw [T]
    unfold hObs FranklV22YZEndpointGibbs.H FranklV22YZEndpointGibbs.E FranklV22YZEndpointGibbs.push
    simp [p1]
  have U0 : hc p U (K 0)=hObs p U := by
    unfold FranklV22YZReceiptFuture.cond
    rw [R0,sub_zero]
    exact det_relabel_equal p p0 _ _ ⟨Prod.snd,rfl⟩ ⟨fun u=>(a,u),by funext z; exact Prod.ext (Ha z) rfl⟩
  rw [G,U0] at S
  linarith only [S]

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.actual_held_seed_entropy_chain
