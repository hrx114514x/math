import Suite.FKSSamplingBasicChargeBudget
import Suite.FKSSamplingExecArbitraryBig
namespace FKS
open LeanSuite.SamplingThinning
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]
def samplingExecAnyBasicCharged (ed : E→Finset V) (n : ℕ) (q : E→ℚ) :
    Option (List (SamplingAtom E)) × SamplingBasicCharge :=
  let X := {e : E // 0<q e}
  let f : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let R := samplingExecBasicCharged n (n+1) V X (fun e=>ed e.val) (fun e=>q e.val)
  (R.1.map (samplingLiftList f),⟨R.2.ratOps+Fintype.card E,R.2.queries,R.2.frames⟩)
theorem sampling_exec_any_basic_charged_result (ed : E→Finset V) (n : ℕ) (q : E→ℚ) :
    (samplingExecAnyBasicCharged ed n q).1=samplingExecAnyBasic ed n q := by
  simp only [samplingExecAnyBasicCharged,samplingExecAnyBasic,sampling_exec_basic_charged_result]

def samplingBasicRatEnvelope (n : ℕ) : ℕ :=
  let N := samplingExplicitFuel n
  let B := samplingExplicitBitCap n
  let U := 1+N+n+n*n
  let A := n*(2*n+24)+10*n+100+
    (n*(U+1)+n*(3*(U+n)+1)+n*(2*(U+n)+1))
  (n+1)*A+ (N*(samplingReducedUpdateRatBudget n (1+N) B+(2*(N+1)+B+1))+
      N*(2*(N+1)+B+1)+n*(3*(1+N+n)+1))+n
def samplingBasicQueryEnvelope (n v : ℕ) : ℕ :=
  let N := samplingExplicitFuel n
  let U := 1+N+n+n*n
  let Q := n*(n+2*n*v+n^2*v^2+v*v*n+n+v+4)+
    n*(1+(n+1)*(v+1))+4*(U+n)*n*n
  (n+1)*Q+N*samplingReducedUpdateConflictBudget n (1+N)

set_option maxHeartbeats 3500000 in
theorem sampling_exec_any_basic_charged_budget (ed : E→Finset V) (n : ℕ) (hn : 2≤n)
    (q : E→ℚ) (hE : Fintype.card E≤n) (hr : ∀ e,2≤(ed e).card ∧ (ed e).card≤n)
    (hq : (fun e=>(q e:ℝ))∈(fracSet ed).extremePoints ℝ) :
    (samplingExecAnyBasicCharged ed n q).2.ratOps≤samplingBasicRatEnvelope n ∧
    (samplingExecAnyBasicCharged ed n q).2.queries≤samplingBasicQueryEnvelope n (Fintype.card V+n) := by
  classical
  let x (e : E) := (q e:ℝ)
  let P (e : E) := 0<q e
  let X := {e : E // P e}
  let ed' (e : X) := ed e.val
  let q' (e : X) := q e.val
  let x' (e : X) := x e.val
  have HP : P=(fun e=>0<x e) := by
    funext e
    apply propext
    change (0:ℚ)<q e ↔ (0:ℝ)<(q e:ℝ)
    exact_mod_cast Iff.rfl
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e).1)
  have hAux (W : E→Prop) (h : W=(fun e=>0<x e)) (I : Fintype {e : E // W e}) :
      (fun e : {e : E // W e}=>x e.val)∈
        (@fracSet V {e : E // W e} _ I (fun e=>ed e.val)).extremePoints ℝ := by
    subst W
    have hF := gain_positive_support_extreme ed x hq hne
    convert hF using 1
    apply congrArg (Set.extremePoints ℝ)
    exact congrArg (fun J : Fintype {e : E // 0<x e} =>
      @fracSet V {e : E // 0<x e} _ J (fun e=>ed e.val)) (Subsingleton.elim _ _)
  have hpos : x'∈(fracSet ed').extremePoints ℝ := hAux P HP _
  have hX : Fintype.card X≤n :=
    (Fintype.card_le_of_injective (Subtype.val : X→E) Subtype.val_injective).trans hE
  have hpos' (e : X) : 0<x' e := by
    change 0<x e.val
    rw [← show P e.val ↔ 0<x e.val from Iff.of_eq (congrFun HP e.val)]
    exact e.property
  have H := sampling_exec_basic_charged_budget n hn (Fintype.card V+n) (Fintype.card X) V X rfl
    (n+1) (by omega) ed' x' q' (Nat.add_le_add_left hX _) hX (fun e=>hr e.val)
    hpos hpos' (fun _=>rfl)
  constructor
  · unfold samplingExecAnyBasicCharged samplingBasicRatEnvelope
    apply (Nat.add_le_add H.1 hE).trans
    dsimp only
    gcongr
  · unfold samplingExecAnyBasicCharged samplingBasicQueryEnvelope
    apply H.2.trans
    dsimp only
    gcongr

def samplingExecSpliceListsCharged (ed : E→Finset V) (n : ℕ) :
    List ((E→ℚ)×ℚ) → Option (List (ℚ×List (SamplingAtom E))) × SamplingBasicCharge
  | [] => (some [],⟨0,0,0⟩)
  | a::As =>
    let P := samplingExecAnyBasicCharged ed n a.1
    let Q := samplingExecSpliceListsCharged ed n As
    let R := match P.1,Q.1 with
      | some L,some R => some ((a.2,L)::R)
      | _,_ => none
    (R,⟨P.2.ratOps+Q.2.ratOps,P.2.queries+Q.2.queries,P.2.frames+Q.2.frames⟩)
theorem sampling_exec_splice_lists_charged_result (ed : E→Finset V) (n : ℕ)
    (L : List ((E→ℚ)×ℚ)) :
    (samplingExecSpliceListsCharged ed n L).1=samplingExecSpliceLists ed n L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [samplingExecSpliceListsCharged,samplingExecSpliceLists,
      sampling_exec_any_basic_charged_result,ih]
    rfl
theorem sampling_exec_splice_lists_charged_budget (ed : E→Finset V) (n : ℕ) (hn : 2≤n)
    (L : List ((E→ℚ)×ℚ)) (hE : Fintype.card E≤n) (hr : ∀ e,2≤(ed e).card ∧ (ed e).card≤n)
    (hL : ∀ a∈L,(fun e=>(a.1 e:ℝ))∈(fracSet ed).extremePoints ℝ) :
    (samplingExecSpliceListsCharged ed n L).2.ratOps≤L.length*samplingBasicRatEnvelope n ∧
    (samplingExecSpliceListsCharged ed n L).2.queries≤L.length*samplingBasicQueryEnvelope n (Fintype.card V+n) := by
  induction L with
  | nil => simp [samplingExecSpliceListsCharged]
  | cons a L ih =>
    have hA := sampling_exec_any_basic_charged_budget ed n hn a.1 hE hr
      (hL a List.mem_cons_self)
    have hR := ih (fun b hb=>hL b (List.mem_cons_of_mem _ hb))
    simp only [samplingExecSpliceListsCharged,List.length_cons,Nat.add_mul,one_mul]
    exact ⟨(Nat.add_le_add hA.1 hR.1).trans_eq (Nat.add_comm _ _),
      (Nat.add_le_add hA.2 hR.2).trans_eq (Nat.add_comm _ _)⟩
#print axioms sampling_exec_splice_lists_charged_result
#print axioms sampling_exec_splice_lists_charged_budget
end FKS
