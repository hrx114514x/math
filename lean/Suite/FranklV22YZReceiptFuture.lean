import Suite.FranklV22YZExteriorPrices
import Suite.FranklV22YZEndpointSharpActual
namespace FranklV22YZReceiptFuture
open Finset Real FranklV22YZEndpointGibbs
open scoped BigOperators
variable {Ω A B C D : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
noncomputable def hObs (p : Ω→ℝ) (a : Ω→A) := H (push a p)
def pair (a : Ω→A) (b : Ω→B) : Ω→A×B := fun i=>(a i,b i)
noncomputable def cond (p : Ω→ℝ) (b : Ω→B) (a : Ω→A) := hObs p (pair a b)-hObs p a
noncomputable def mi (p : Ω→ℝ) (b : Ω→B) (r : Ω→D) (c : Ω→C) :=
  cond p b c-cond p b (pair c r)
theorem deterministic_relabel (p : Ω→ℝ) (hp : ∀ i,0≤p i) (a : Ω→A) (g : A→B) :
    hObs p (g ∘ a)≤hObs p a := by
  unfold hObs
  rw [←push_comp]
  exact entropy_push_le g _ (push_nonneg a p hp)
theorem det_relabel_equal (p : Ω→ℝ) (hp : ∀ i,0≤p i) (a : Ω→A) (b : Ω→B)
    (h₁ : ∃ f : A→B, b=f ∘ a) (h₂ : ∃ g : B→A,a=g ∘ b) : hObs p a=hObs p b := by
  obtain ⟨f,F⟩ := h₁
  obtain ⟨g,G⟩ := h₂
  apply le_antisymm
  · rw [G]; exact deterministic_relabel p hp b g
  · rw [F]; exact deterministic_relabel p hp a f
theorem future_bit_deduction (p : Ω→ℝ) (hp : ∀ i,0≤p i) (b : Ω→B) (t : Ω→A) (r : Ω→D) (c : Ω→C)
    (hB : ∃ f : B→A,t=f ∘ b) (hR : ∃ f : D→A,t=f ∘ r) :
    mi p b r (pair c t)=mi p b r c-cond p t c := by
  obtain ⟨f,F⟩ := hB
  obtain ⟨g,G⟩ := hR
  have H₁ : hObs p (pair (pair c t) b)=hObs p (pair c b) := by
    apply det_relabel_equal p hp
    · exact ⟨fun z=>(z.1.1,z.2),rfl⟩
    · refine ⟨fun z=>((z.1,f z.2),z.2),?_⟩
      rw [F]
      rfl
  have H₂ : hObs p (pair (pair c t) r)=hObs p (pair c r) := by
    apply det_relabel_equal p hp
    · exact ⟨fun z=>(z.1.1,z.2),rfl⟩
    · refine ⟨fun z=>((z.1,g z.2),z.2),?_⟩
      rw [G]
      rfl
  have H₃ : hObs p (pair (pair (pair c t) r) b)=hObs p (pair (pair c r) b) := by
    apply det_relabel_equal p hp
    · exact ⟨fun z=>((z.1.1.1,z.1.2),z.2),rfl⟩
    · refine ⟨fun z=>(((z.1.1,g z.1.2),z.1.2),z.2),?_⟩
      rw [G]
      rfl
  unfold mi cond
  rw [H₁,H₂,H₃]
  ring

theorem prefix_future_diff (p : Ω→ℝ) (hp : ∀ i,0≤p i) (b : Ω→B) (r : Ω→D) (c d : Ω→C)
    (h₁ : ∃ f : C×B→C,d=f ∘ pair c b)
    (h₂ : ∃ g : C→C×B,pair c b=g ∘ d) :
    mi p b r c=(hObs p d-hObs p (pair d r))-(hObs p c-hObs p (pair c r)) := by
  obtain ⟨f,F⟩ := h₁
  obtain ⟨g,G⟩ := h₂
  have H₁ : hObs p (pair c b)=hObs p d := det_relabel_equal p hp _ _ ⟨f,F⟩ ⟨g,G⟩
  have H₂ : hObs p (pair (pair c r) b)=hObs p (pair d r) := by
    apply det_relabel_equal p hp
    · refine ⟨fun z=>(f (z.1.1,z.2),z.1.2),?_⟩
      rw [F]
      rfl
    · refine ⟨fun z=>(((g z.1).1,z.2),(g z.1).2),?_⟩
      funext i
      have H := congrFun G i
      change (((c i,r i),b i))=(((g (d i)).1,r i),(g (d i)).2)
      rw [show g (d i)=(c i,b i) by exact H.symm]
  unfold mi cond
  rw [H₁,H₂]
  ring
theorem actual_future_receipt_telescopes (n : ℕ) (p : Ω→ℝ) (hp : ∀ i,0≤p i)
    (pre : ℕ→Ω→C) (word : ℕ→Ω→B) (bit : ℕ→Ω→A) (r : Ω→D)
    (happen : ∀ i<n,∃ f : C×B→C,pre (i+1)=f ∘ pair (pre i) (word i))
    (hrecover : ∀ i<n,∃ g : C→C×B,pair (pre i) (word i)=g ∘ pre (i+1))
    (hbit : ∀ i<n,∃ f : B→A,bit i=f ∘ word i)
    (hobs : ∀ i<n,∃ f : D→A,bit i=f ∘ r)
    (hFinal : ∃ f : C→D,r=f ∘ pre n) :
    ∑ i∈range n, mi p (word i) r (pair (pre i) (bit i)) =
      cond p r (pre 0) - ∑ i∈range n,cond p (bit i) (pre i) := by
  have step (i : ℕ) (hi : i∈range n) :
      mi p (word i) r (pair (pre i) (bit i)) =
        (hObs p (pre (i+1))-hObs p (pair (pre (i+1)) r))-
        (hObs p (pre i)-hObs p (pair (pre i) r))-cond p (bit i) (pre i) := by
    have h := mem_range.mp hi
    rw [future_bit_deduction p hp _ _ _ _ (hbit i h) (hobs i h),
      prefix_future_diff p hp _ _ _ _ (happen i h) (hrecover i h)]
  have Tel (f : ℕ→ℝ) (n : ℕ) : ∑ i∈range n,(f (i+1)-f i)=f n-f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  rw [sum_congr rfl step, sum_sub_distrib]
  rw [Tel (fun i=>hObs p (pre i)-hObs p (pair (pre i) r)) n]
  have H : hObs p (pair (pre n) r)=hObs p (pre n) := by
    obtain ⟨f,F⟩ := hFinal
    apply det_relabel_equal p hp
    · exact ⟨Prod.fst,rfl⟩
    · refine ⟨fun t=>(t,f t),?_⟩
      rw [F]
      rfl
  unfold cond
  rw [H]
  ring
#print axioms actual_future_receipt_telescopes
end FranklV22YZReceiptFuture
namespace FranklV22YZReceiptFuture
open Finset
open scoped BigOperators
variable {Ω A B C K Z : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype K] [Fintype Z]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq Z]

theorem actual_receipt_nu_sum (n : ℕ) (p : Ω→ℝ) (hp : ∀ i,0≤p i)
    (pre : ℕ→Ω→C) (word : ℕ→Ω→B) (bit : ℕ→Ω→A) (k : Ω→K) (z : Ω→Z)
    (happen : ∀ i<n,∃ f : C×B→C,pre (i+1)=f ∘ pair (pre i) (word i))
    (hrecover : ∀ i<n,∃ g : C→C×B,pair (pre i) (word i)=g ∘ pre (i+1))
    (hbit : ∀ i<n,∃ f : B→A,bit i=f ∘ word i)
    (hobs : ∀ i<n,∃ f : K×Z→A,bit i=f ∘ pair k z)
    (hFinal : ∃ f : C→K×Z,pair k z=f ∘ pre n)
    (hK : ∃ c : C→K,k=c ∘ pre 0) :
    ∑ i∈range n,mi p (word i) (pair k z) (pair (pre i) (bit i)) =
      (cond p z k - ∑ i∈range n,cond p (bit i) (pre i))-mi p z (pre 0) k := by
  rw [actual_future_receipt_telescopes n p hp pre word bit _ happen hrecover hbit hobs hFinal]
  obtain ⟨f,F⟩ := hK
  have A : hObs p (pair (pre 0) (pair k z))=hObs p (pair (pre 0) z) := by
    apply det_relabel_equal p hp
    · exact ⟨fun q=>(q.1,q.2.2),rfl⟩
    · refine ⟨fun q=>(q.1,(f q.1,q.2)),?_⟩
      rw [F]
      rfl
  have B : hObs p (pair (pair k (pre 0)) z)=hObs p (pair (pre 0) z) := by
    apply det_relabel_equal p hp
    · exact ⟨fun q=>(q.1.2,q.2),rfl⟩
    · refine ⟨fun q=>((f q.1,q.1),q.2),?_⟩
      rw [F]
      rfl
  have C : hObs p (pair k (pre 0))=hObs p (pre 0) := by
    apply det_relabel_equal p hp
    · exact ⟨Prod.snd,rfl⟩
    · refine ⟨fun q=>(f q,q),?_⟩
      rw [F]
      rfl
  unfold mi cond
  rw [A,B,C]
  ring

theorem B6_exact {ι : Type*} [Fintype ι] (ν c : ι→ℝ) (lam iota B Cmax : ℝ)
    (h : ∑ i,ν i=lam-iota) :
    (B-2.47)*lam-0.97*∑ i,c i*ν i =
      (B-2.47-0.97*Cmax)*lam+0.97*Cmax*iota+0.97*∑ i,(Cmax-c i)*ν i := by
  simp_rw [sub_mul]
  rw [sum_sub_distrib,←mul_sum,h]
  ring
#print axioms actual_receipt_nu_sum
#print axioms B6_exact
end FranklV22YZReceiptFuture
namespace FranklV22YZReceiptFuture
open Finset
open scoped BigOperators
variable {Ω H K : Type*} [Fintype Ω] [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]
abbrev Bits := Bool×Bool
def face (z : Bits) : Bool := z.1 || z.2
def literalPre (n i : ℕ) (high : Ω→H) (w : Fin n→Ω→Bits) (ω : Ω) :
    H × (Fin n→Option Bits) := (high ω,fun j=>if j.val < i then some (w j ω) else none)
def literalWord (n i : ℕ) (w : Fin n→Ω→Bits) (ω : Ω) : Bits :=
  if h : i < n then w ⟨i,h⟩ ω else (false,false)

theorem actual_paired_receipt (n : ℕ) (p : Ω→ℝ) (hp : ∀ i,0≤p i)
    (high : Ω→H) (count : H→K) (w : Fin n→Ω→Bits) :
    let z : Ω→(Fin n→Bool) := fun ω j=>face (w j ω)
    let k : Ω→K := count ∘ high
    let b : ℕ→Ω→Bits := fun i=>literalWord n i w
    let t : ℕ→Ω→Bool := fun i=>face ∘ b i
    let pre := fun i=>literalPre n i high w
    ∑ i∈range n,mi p (b i) (pair k z) (pair (pre i) (t i)) =
      (cond p z k - ∑ i∈range n,cond p (t i) (pre i))-mi p z (pre 0) k := by
  classical
  dsimp only
  apply actual_receipt_nu_sum n p hp
  · intro i hi
    refine ⟨fun x=>(x.1.1,fun j=>if j.val=i then some x.2 else x.1.2 j),?_⟩
    funext ω
    apply Prod.ext
    · rfl
    · funext j
      change (if j.val < i+1 then some (w j ω) else none)=
        if j.val=i then some (literalWord n i w ω) else if j.val < i then some (w j ω) else none
      by_cases E : j.val=i
      · have E' : j=(⟨i,hi⟩:Fin n) := Fin.ext E
        simp only [E,if_pos rfl,literalWord,dif_pos hi,show i < i+1 by omega]
        rw [E']
        simp
      · rw [if_neg E]
        by_cases L : j.val < i
        · simp [L,show j.val < i+1 by omega]
        · simp [L,show ¬j.val < i+1 by omega]
  · intro i hi
    refine ⟨fun x=>((x.1,fun j=>if j.val < i then x.2 j else none),
      (x.2 ⟨i,hi⟩).getD (false,false)),?_⟩
    funext ω
    apply Prod.ext
    · change literalPre n i high w ω=_
      apply Prod.ext
      · rfl
      · funext j
        change (if j.val < i then some (w j ω) else none)=
          if j.val < i then (if j.val < i+1 then some (w j ω) else none) else none
        by_cases L : j.val < i
        · simp [L,show j.val < i+1 by omega]
        · simp [L]
    · change literalWord n i w ω=(if i < i+1 then some (w ⟨i,hi⟩ ω) else none).getD (false,false)
      simp [literalWord,hi]
  · exact fun i h=>⟨face,rfl⟩
  · intro i hi
    refine ⟨fun r=>r.2 ⟨i,hi⟩,?_⟩
    funext ω
    change face (literalWord n i w ω)=face (w ⟨i,hi⟩ ω)
    simp [literalWord,hi]
  · refine ⟨fun c=>(count c.1,fun j=>face ((c.2 j).getD (false,false))),?_⟩
    funext ω
    apply Prod.ext
    · rfl
    · funext j
      change face (w j ω)=face ((if j.val < n then some (w j ω) else none).getD (false,false))
      simp [j.isLt]
  · exact ⟨fun c=>count c.1,rfl⟩
#print axioms actual_paired_receipt
end FranklV22YZReceiptFuture
namespace FranklV22YZReceiptFuture
open Finset
open scoped BigOperators
open FranklV22YZExteriorPrices
theorem B6_receipt_paid {ι : Type*} [Fintype ι] (ν c : ι→ℝ)
    (lam iota T : ℝ) (h : ∑ i,ν i=lam-iota) (hlam : 0≤lam) :
    (0.84950838+T-9.55)*lam+0.97*6.121807717454*iota+
      0.97*∑ i,(6.121807717454-c i)*ν i
    ≤ (T+(nu:ℝ)-2.47)*lam-0.97*∑ i,c i*ν i := by
  rw [B6_exact ν c lam iota (T+(nu:ℝ)) 6.121807717454 h]
  have C := directed_payment_constants.2.2.1
  have H : ((0.84950838:ℚ):ℝ) < ((9.55+nu-2.47-0.97*6.121807717454:ℚ):ℝ) :=
    Rat.cast_lt.mpr C
  push_cast at H
  have L : 0.84950838+T-9.55≤T+(nu:ℝ)-2.47-0.97*6.121807717454 := by linarith only [H]
  linarith only [mul_le_mul_of_nonneg_right L hlam]
#print axioms B6_receipt_paid
end FranklV22YZReceiptFuture
