import Suite.FranklV22ThreeCopyKLGroup
import Suite.FranklV22ThreeCopyStoppedChain
namespace FranklHeldOrientationFinite
open scoped BigOperators
open Finset Real
open FranklV22ThreeCopyKLGroup (term normalized_term)
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

structure Law (S : Type*) [Fintype S] where
  p : S→ℝ
  nonneg : ∀ i, 0≤p i
  total : ∑ i,p i=1

def KL {S : Type*} [Fintype S] (p q : S→ℝ) : ℝ := ∑ i,term (p i) (q i)

def push (f : A→B) (p : A→ℝ) (b : B) : ℝ :=
  by classical exact ∑ a ∈ univ.filter (fun i => f i=b), p a

theorem push_total (f : A→B) (p : A→ℝ) : ∑ b,push f p b=∑ a,p a := by
  classical
  exact sum_fiberwise univ f p

def pushLaw (f : A→B) (p : Law A) : Law B where
  p := push f p.p
  nonneg := fun _=>sum_nonneg (fun i _=>p.nonneg i)
  total := (push_total f p.p).trans p.total

def weighted (w : A→ℝ) (u : A→B→ℝ) (b : B) := ∑ a,w a*u a b

theorem kl_weighted (w : A→ℝ) (u : A→B→ℝ) (q : B→ℝ)
    (hw : ∀ a,0≤w a) (hn : ∑ a,w a=1) (hu : ∀ a b,0≤u a b)
    (hq : ∀ b,0<q b) :
    KL (weighted w u) q ≤ ∑ a,w a*KL (u a) q := by
  unfold KL
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b hb
  let r (a : A) := u a b/q b
  have hr : ∀ a∈(univ:Finset A),r a∈Set.Ici (0:ℝ) := fun a _=>div_nonneg (hu a b) (hq b).le
  have H := strictConvexOn_mul_log.convexOn.map_sum_le
    (t:=(univ:Finset A)) (w:=w) (p:=r) (fun a _=>hw a) hn hr
  change ((∑ a,w a*r a)*log (∑ a,w a*r a))≤∑ a,w a*(r a*log (r a)) at H
  have E : (∑ a,w a*r a)=weighted w u b/q b := by
    rw [weighted,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simp [r,mul_div_assoc]
  rw [E] at H
  have HM := mul_le_mul_of_nonneg_left H (hq b).le
  rw [normalized_term (hq b),Finset.mul_sum] at HM
  apply HM.trans_eq
  apply Finset.sum_congr rfl
  intro a _
  calc
    q b*(w a*(r a*log (r a))) = w a*(q b*(r a*log (r a))) := by ring
    _ = w a*term (u a b) (q b) := by rw [normalized_term (hq b)]

def first (P : Law (A×B)) : Law A where
  p a := ∑ b,P.p (a,b)
  nonneg a := sum_nonneg (fun b _=>P.nonneg (a,b))
  total := (Fintype.sum_prod_type P.p).symm.trans P.total

def conditional (P : Law (A×B)) (fallback : Law B) (a : A) : Law B := by
  by_cases h : (first P).p a=0
  · exact fallback
  · exact ⟨fun b=>P.p (a,b)/(first P).p a,
       fun b=>div_nonneg (P.nonneg (a,b)) ((first P).nonneg a),
       by rw [←Finset.sum_div]; exact div_self h⟩

theorem conditional_reconstruct (P : Law (A×B)) (fallback : Law B) (a : A) (b : B) :
    (first P).p a*(conditional P fallback a).p b=P.p (a,b) := by
  by_cases h : (first P).p a=0
  · rw [h,zero_mul]
    have H : P.p (a,b)≤(first P).p a := by
      exact Finset.single_le_sum (fun d _=>P.nonneg (a,d)) (mem_univ b)
    rw [h] at H
    exact (le_antisymm H (P.nonneg (a,b))).symm
  · simp only [conditional,h,dif_neg]
    exact mul_div_cancel₀ _ h

def productRef (p : A→ℝ) (q : B→ℝ) (v : A×B) := p v.1*q v.2

theorem product_chain (P : Law (A×B)) (fallback : Law B) (p : A→ℝ) (q : B→ℝ)
    (hp : ∀ a,0<p a) (hq : ∀ b,0<q b) :
    KL P.p (productRef p q) =
      KL (first P).p p +∑ a,(first P).p a*KL (conditional P fallback a).p q := by
  unfold KL
  rw [Fintype.sum_prod_type]
  have H := FranklV22ThreeCopyStoppedChain.conditional_kl_chain
    (first P).p p (fun a=>(conditional P fallback a).p) (fun _=>q)
    (fun a=>(conditional P fallback a).total) (fun a _=>(hp a).ne')
      (fun _ b _=>(hq b).ne')
  simp_rw [conditional_reconstruct] at H
  exact H

variable {D : Type*} [Fintype D]

def mapPair (f : A→B) (g : C→D) (v : A×C) : B×D := (f v.1,g v.2)

theorem push_pair_apply (f : A→B) (g : C→D) (P : A×C→ℝ) (b : B) (d : D) :
    push (mapPair f g) P (b,d) = push f (fun a=>push g (fun c=>P (a,c)) d) b := by
  classical
  simp only [push,sum_filter,Fintype.sum_prod_type,mapPair,Prod.mk.injEq]
  apply sum_congr rfl
  intro a _
  by_cases H : f a=b <;> simp [H]

theorem first_mapPair (P : Law (A×C)) (f : A→B) (g : C→D) (b : B) :
    (first (pushLaw (mapPair f g) P)).p b = push f (first P).p b := by
  classical
  change (∑ d,push (mapPair f g) P.p (b,d)) = push f (first P).p b
  simp_rw [push_pair_apply]
  unfold push
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  exact push_total g (fun c=>P.p (a,c))

def jointWeight (f : A→B) (p : A→ℝ) (b : B) (a : A) : ℝ :=
  by classical exact if f a=b then p a/push f p b else 0

theorem joint_weight_total (f : A→B) (p : A→ℝ) (b : B) (h : push f p b≠0) :
    ∑ a,jointWeight f p b a=1 := by
  classical
  simp only [jointWeight,←sum_filter,←sum_div]
  change push f p b / push f p b=1
  exact div_self h

theorem coarse_conditional_weighted (P : Law (A×C)) (f : A→B) (g : C→D)
    (r : Law C) (r' : Law D) (b : B) (d : D)
    (h : push f (first P).p b≠0) :
    (conditional (pushLaw (mapPair f g) P) r' b).p d =
      weighted (jointWeight f (first P).p b)
         (fun a => push g (conditional P r a).p) d := by
  classical
  have hh : (first (pushLaw (mapPair f g) P)).p b≠0 := by
    rw [first_mapPair]; exact h
  simp only [conditional,dif_neg hh]
  change push (mapPair f g) P.p (b,d) / (first (pushLaw (mapPair f g) P)).p b = _
  rw [first_mapPair]
  rw [push_pair_apply]
  unfold weighted
  rw [push,Finset.sum_div]
  simp only [jointWeight,←sum_filter,ite_mul,zero_mul]
  apply sum_congr rfl
  intro a _
  rw [div_mul_eq_mul_div]
  congr 1
  simp only [push,Finset.mul_sum]
  apply sum_congr rfl
  intro c _
  exact (conditional_reconstruct P r a c).symm

/-- Conditioning on a held omission bit of the first orientation rather
than the first orientation itself loses conditional KL. Both distributions
are constructed by actual finite pushforward of one joint law. -/
theorem conditional_coarsening (P : Law (A×C)) (f : A→B) (g : C→D)
    (r : Law C) (r' : Law D) (q : D→ℝ) (hq : ∀ i,0<q i) :
    (∑ b,(first (pushLaw (mapPair f g) P)).p b*
       KL (conditional (pushLaw (mapPair f g) P) r' b).p q) ≤
      ∑ a,(first P).p a*KL (push g (conditional P r a).p) q := by
  classical
  let M := (first P).p
  let K (a : A) := KL (push g (conditional P r a).p) q
  rw [←sum_fiberwise univ f (fun a=>M a*K a)]
  apply sum_le_sum
  intro b _
  rw [first_mapPair]
  change push f M b * _ ≤ _
  by_cases H : push f M b=0
  · rw [H,zero_mul]
    have Hzero (a : A) (ha : a∈univ.filter (fun i=>f i=b)) : M a=0 := by
      have J : M a≤push f M b := single_le_sum (fun i _=>(first P).nonneg i) ha
      rw [H] at J
      exact le_antisymm J ((first P).nonneg a)
    rw [show (∑ a∈univ.filter (fun i=>f i=b),M a*K a)=0 by
      exact sum_eq_zero (fun a ha=>by rw [Hzero a ha,zero_mul])]
  · let w := jointWeight f M b
    have hM : 0≤push f M b := sum_nonneg (fun i _=>(first P).nonneg i)
    have hw : ∀ a,0≤w a := by
      intro a
      unfold w jointWeight
      split
      · exact div_nonneg ((first P).nonneg a) hM
      · exact le_rfl
    have HU : ∀ a d,0≤push g (conditional P r a).p d :=
      fun a d=>(pushLaw g (conditional P r a)).nonneg d
    have A := kl_weighted w (fun a=>push g (conditional P r a).p) q hw
      (joint_weight_total f M b H) HU hq
    have E : (conditional (pushLaw (mapPair f g) P) r' b).p =
        weighted w (fun a=>push g (conditional P r a).p) := by
      funext d
      exact coarse_conditional_weighted P f g r r' b d H
    rw [E]
    apply (mul_le_mul_of_nonneg_left A hM).trans_eq
    rw [mul_sum]
    simp only [w,jointWeight,ite_mul,zero_mul,mul_ite,mul_zero,←sum_filter]
    apply sum_congr rfl
    intro a _
    change push f M b * (M a / push f M b * K a)=M a*K a
    rw [←mul_assoc,mul_div_cancel₀ _ H]

variable {J : Type*} [Fintype J]

/-- Single induction step, with arbitrary finite tails and arbitrary
correlations in the input law. Only the reference, not the input, factors. -/
theorem product_budget_step (P : Law (A×C))
    (f : J→A→B) (g : J→C→D) (u : Law A) (v : J→Law B)
    (r : Law C) (s : J→Law D) (κ : ℝ)
    (uPos : ∀ a,0<u.p a) (vPos : ∀ j b,0<(v j).p b)
    (rPos : ∀ c,0<r.p c) (sPos : ∀ j d,0<(s j).p d)
    (localBound : ∀ p : Law A, (∑ j, KL (push (f j) p.p) (v j).p)≤κ*KL p.p u.p)
    (tailBound : ∀ p : Law C, (∑ j, KL (push (g j) p.p) (s j).p)≤κ*KL p.p r.p) :
    (∑ j,KL (push (mapPair (f j) (g j)) P.p) (productRef (v j).p (s j).p))≤
      κ*KL P.p (productRef u.p r.p) := by
  let Q (j : J) := pushLaw (mapPair (f j) (g j)) P
  have eqj (j : J) :
      KL (push (mapPair (f j) (g j)) P.p) (productRef (v j).p (s j).p) =
        KL (push (f j) (first P).p) (v j).p+
          ∑ b,(first (Q j)).p b*KL (conditional (Q j) (s j) b).p (s j).p := by
    change KL (Q j).p _ = _
    rw [product_chain (Q j) (s j) _ _ (vPos j) (sPos j)]
    have E : (first (Q j)).p = push (f j) (first P).p := by
      funext b
      exact first_mapPair P (f j) (g j) b
    rw [E]
  simp_rw [eqj]
  rw [sum_add_distrib,product_chain P r _ _ uPos rPos, mul_add]
  apply add_le_add (localBound (first P))
  apply (sum_le_sum (fun j _=>conditional_coarsening P (f j) (g j) r (s j) (s j).p (sPos j))).trans
  calc
    _ = ∑ a,(first P).p a*(∑ j,KL (push (g j) (conditional P r a).p) (s j).p) := by
      rw [sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ a,(first P).p a*(κ*KL (conditional P r a).p r.p) :=
      sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (tailBound (conditional P r a)) ((first P).nonneg a))
    _ = _ := by rw [Finset.mul_sum]; apply sum_congr rfl; intro a _; ring

universe u
def Word (S : Type u) : Nat→Type u
  | 0 => PUnit
  | n+1 => S×Word S n

instance wordFinite (S : Type*) [Fintype S] (n : Nat) : Fintype (Word S n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (S×Word S n))

def mapWord (f : A→B) : (n : ℕ)→Word A n→Word B n
  | 0, _ => PUnit.unit
  | n+1, v => (f v.1,mapWord f n v.2)

def combineLaw (u : Law A) (v : Law B) : Law (A×B) where
  p := productRef u.p v.p
  nonneg p := mul_nonneg (u.nonneg p.1) (v.nonneg p.2)
  total := by rw [Fintype.sum_prod_type]; simp only [productRef,←Finset.mul_sum,v.total,mul_one,u.total]

def productWord (u : Law A) : (n : Nat) → Law (Word A n)
  | 0 => ⟨fun _=>1,fun _=>zero_le_one,by change (∑ _ : PUnit, (1:ℝ))=1; simp⟩
  | n+1 => combineLaw u (productWord u n)

theorem productWord_pos (u : Law A) (h : ∀ a,0<u.p a) (n : ℕ) :
    ∀ x,0<(productWord u n).p x := by
  induction n with
  | zero => intro; exact zero_lt_one
  | succ n ih =>
    intro x
    exact mul_pos (h x.1) (ih x.2)

/-- Finite tensor reduction for a family of repeated deterministic masks,
with only the one-site entropy inequality as hypothesis. -/
theorem product_word_budget
    (f : J→A→B) (u : Law A) (v : J→Law B) (κ : ℝ)
    (uPos : ∀ a,0<u.p a) (vPos : ∀ j b,0<(v j).p b)
    (localBound : ∀ p : Law A, (∑ j,KL (push (f j) p.p) (v j).p)≤κ*KL p.p u.p)
    (n : ℕ) (P : Law (Word A n)) :
    (∑ j,KL (push (mapWord (f j) n) P.p) (productWord (v j) n).p)≤
      κ*KL P.p (productWord u n).p := by
  induction n with
  | zero =>
    have H : P.p PUnit.unit=1 := by have H := P.total; change (∑ a : PUnit,P.p a)=1 at H; simpa using H
    have HP : ∀ w : Word A 0,P.p w=1 := by
      intro w; cases w; exact H
    have HQ (j : J) : ∀ w : Word B 0,push (mapWord (f j) 0) P.p w=1 := by
      intro w; cases w
      simp only [push, mapWord, filter_true_of_mem (fun _ _=>rfl)]
      exact P.total
    simp [KL, productWord, term, HP, HQ]
  | succ n ih =>
    exact product_budget_step P f (fun j=>mapWord (f j) n) u v
      (productWord u n) (fun j=>productWord (v j) n) κ uPos vPos
      (productWord_pos u uPos n) (fun j=>productWord_pos (v j) (vPos j) n) localBound ih

def uniformFin (k : ℕ) (hk : 0<k) : Law (Fin k) where
  p := fun _=>1/(k:ℝ)
  nonneg := fun _=>by positivity
  total := by
    have K : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
    simp [K]

def ber (s : ℝ) (hs : 0≤s) (ht : s≤1) : Law Bool where
  p := fun b=>if b then s else 1-s
  nonneg := fun b=>by cases b <;> simp [hs,sub_nonneg.mpr ht]
  total := by simp [Fintype.sum_bool]

def omission {k : ℕ} (j a : Fin k) : Bool := decide (a=j)

theorem prob_le_one {S : Type*} [Fintype S] (P : Law S) (i : S) : P.p i≤1 := by
  rw [←P.total]
  exact single_le_sum (fun a _=>P.nonneg a) (mem_univ i)

theorem omission_ber {k : ℕ} (p : Law (Fin k)) (j : Fin k) :
    push (omission j) p.p = (ber (p.p j) (p.nonneg j) (prob_le_one p j)).p := by
  classical
  have H : push (omission j) p.p true=p.p j := by
    unfold push omission
    simp only [decide_eq_true_eq]
    rw [show (univ.filter (fun i : Fin k=>i=j))={j} by ext i; simp]
    simp
  funext b
  cases b
  · have T := push_total (omission j) p.p
    rw [p.total,Fintype.sum_bool,H] at T
    change push (omission j) p.p false=1-p.p j
    linarith only [T]
  · exact H

theorem actual_omission_tensor {k : ℕ} (hk : 1<k) (κ : ℝ)
    (one_site : ∀ p : Law (Fin k),
      (∑ j,KL (ber (p.p j) (p.nonneg j) (prob_le_one p j)).p
        (ber (1/(k:ℝ)) (by positivity)
          (by exact div_le_one (by exact_mod_cast lt_trans Nat.zero_lt_one hk) |>.2 (by exact_mod_cast hk.le))).p)
        ≤ κ*KL p.p (uniformFin k (lt_trans Nat.zero_lt_one hk)).p)
    (n : ℕ) (P : Law (Word (Fin k) n)) :
    (∑ j : Fin k,KL (push (mapWord (omission j) n) P.p)
      (productWord (ber (1/(k:ℝ)) (by positivity)
        (by exact div_le_one (by exact_mod_cast lt_trans Nat.zero_lt_one hk) |>.2 (by exact_mod_cast hk.le))) n).p)≤
      κ*KL P.p (productWord (uniformFin k (lt_trans Nat.zero_lt_one hk)) n).p := by
  have K : (1:ℝ)<(k:ℝ) := by exact_mod_cast hk
  have tPos : 0<(1:ℝ)/(k:ℝ) := by positivity
  have tLt : (1:ℝ)/(k:ℝ)<1 := (div_lt_one (zero_lt_one.trans K)).2 K
  let u := uniformFin k (lt_trans Nat.zero_lt_one hk)
  let v := ber (1/(k:ℝ)) tPos.le tLt.le
  have uPos : ∀ a, 0<u.p a := fun i=>tPos
  have vPos : ∀ j : Fin k,∀ b,0<v.p b := by
    intro j b
    cases b
    · exact sub_pos.mpr tLt
    · exact tPos
  refine product_word_budget omission u (fun _=>v) κ uPos vPos ?_ n P
  intro p
  simp_rw [omission_ber]
  exact one_site p

end
end FranklHeldOrientationFinite
#print axioms FranklHeldOrientationFinite.kl_weighted
#print axioms FranklHeldOrientationFinite.product_chain
#print axioms FranklHeldOrientationFinite.conditional_coarsening
#print axioms FranklHeldOrientationFinite.product_budget_step
#print axioms FranklHeldOrientationFinite.product_word_budget
#print axioms FranklHeldOrientationFinite.actual_omission_tensor
