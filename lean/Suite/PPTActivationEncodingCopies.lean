import Suite.PPTActivationEncodingAssignedTensor
import Suite.PPTActivationEncodingScore
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open PPTActivationEffects PPTActivationFiniteGame
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {T K Q X Y A B L M : Type}
  [Fintype T] [DecidableEq T] [Fintype K] [Fintype Q] [DecidableEq Q]
  [Fintype A] [Fintype B] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B] [DecidableEq L] [DecidableEq M]

def assignmentLocal (S : T→Finset Q) (qmap : T→Q→X) (U : X→L→Matrix A A ℂ)
    (idle : L) (t : T) (q : Q) (a : L) : Matrix A A ℂ :=
  if q∈S t then U (qmap t q) a else idleMeasurement idle a

def assignmentTensor (S : T→Finset Q) (qmap : T→Q→X) (U : X→L→Matrix A A ℂ)
    (idle : L) (q : Q) (a : T→L) : Matrix (T→A) (T→A) ℂ :=
  tensorProductMatrix (fun t=>assignmentLocal S qmap U idle t q (a t))

theorem assignmentTensor_projection (S : T→Finset Q) (qmap : T→Q→X) (U : X→L→Matrix A A ℂ)
    (idle : L) (pr : ∀ x a,OrthogonalProjection (U x a)) (q : Q) (a : T→L) :
    OrthogonalProjection (assignmentTensor S qmap U idle q a) := by
  apply assigned_tensor_projection
  intro t
  unfold assignmentLocal
  split
  · exact pr _ _
  · exact idle_measurement_projection _ _

theorem assignmentTensor_povm (S : T→Finset Q) (qmap : T→Q→X) (U : X→L→Matrix A A ℂ)
    (idle : L) (pr : ∀ x,POVM (U x)) (q : Q) :
    POVM (assignmentTensor S qmap U idle q) := by
  apply assigned_tensor_povm
  intro t
  by_cases e : q∈S t
  · have eq : assignmentLocal S qmap U idle t q=U (qmap t q) := funext (fun a=>by simp [assignmentLocal,e])
    rw [eq]
    exact pr (qmap t q)
  · have eq : assignmentLocal S qmap U idle t q=idleMeasurement idle := funext (fun a=>by simp [assignmentLocal,e])
    rw [eq]
    exact idle_measurement_povm (A:=A) idle

theorem assignmentTensor_commutes (u : Q→K→ℝ) (S : T→Finset Q) (qmap : T→Q→X)
    (U : X→L→Matrix A A ℂ) (idle : L) (pr : ∀ x a a',Commute (U x a) (U x a'))
    (orth : ∀ t q r, q∈S t → r∈S t → q≠r → encodingRealGram u q r=0)
    (q r : Q) (a b : T→L) (h : encodingRealGram u q r≠0) :
    Commute (assignmentTensor S qmap U idle q a) (assignmentTensor S qmap U idle r b) := by
  change _ * _ = _ * _
  simp only [assignmentTensor, tensorProductMatrix_mul]
  apply congrArg
  funext t
  by_cases hq : q∈S t
  · by_cases hr : r∈S t
    · have same : q=r := by by_contra! e; exact h (orth t q r hq hr e)
      subst r
      simpa only [assignmentLocal,if_pos hq] using (pr (qmap t q) (a t) (b t)).eq
    · simpa only [assignmentLocal,if_pos hq,if_neg hr] using
        (idle_measurement_commutes idle (b t) (U (qmap t q) (a t))).symm.eq
  · simp only [assignmentLocal,if_neg hq]
    exact (idle_measurement_commutes idle (a t) _).eq

/-- A single game copy with zero weight forces the entire true tensor
Born weight to vanish, with no positivity or independence assumption on
the selected answer tables beyond the stated product resource. -/
theorem assigned_tensor_zero_at_one_copy
    (S : T→Finset Q) (xmap : T→Q→X) (ymap : T→Q→Y)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (il : L) (im : M) (Ω : Matrix (A×B) (A×B) ℂ)
    (q r : Q) (a : T→L) (b : T→M) (t : T)
    (hq : q∈S t) (hr : r∈S t)
    (hwin : weight Ω (U (xmap t q) (a t)) (V (ymap t r) (b t))=0) :
    weight (partyTensorPower (fun _ : T=>Ω)) (assignmentTensor S xmap U il q a)
      (assignmentTensor S ymap V im r b)=0 := by
  unfold assignmentTensor
  rw [assigned_tensor_Born_factorization]
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  simpa only [assignmentLocal,if_pos hq,if_pos hr] using hwin

/-- Choice of representatives in one single assigned copy turns any putative
large-support table into a losing deterministic response pair. -/
theorem assigned_tensor_large_support_forces_losing
    (S : T→Finset Q) (xmap : T→Q→X) (ymap : T→Q→Y)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (il : L) (im : M) (Ω : Matrix (A×B) (A×B) ℂ)
    (lose : ∀ f : X→L,∀ g : Y→M,∃ x y,weight Ω (U x (f x)) (V y (g y))=0)
    (W : Finset Q) (t : T)
    (contained : S t ⊆ W)
    (pinX : ∀ x,∃ q∈S t,xmap t q=x)
    (pinY : ∀ y,∃ r∈S t,ymap t r=y)
    (af : (↑W : Type)→T→L) (bf : (↑W : Type)→T→M) :
    ∃ q r : (↑W : Type), weight (partyTensorPower (fun _ : T=>Ω))
      (assignmentTensor S xmap U il q.val (af q))
      (assignmentTensor S ymap V im r.val (bf r))=0 := by
  classical
  choose qa qam qaval using pinX
  choose qb qbm qbval using pinY
  let qs (x : X) : (↑W : Type) := ⟨qa x,contained (qam x)⟩
  let rs (y : Y) : (↑W : Type) := ⟨qb y,contained (qbm y)⟩
  obtain ⟨x,y,zero⟩ := lose (fun x=>af (qs x) t) (fun y=>bf (rs y) t)
  refine ⟨qs x,rs y,assigned_tensor_zero_at_one_copy S xmap ymap U V il im Ω
    (qa x) (qb y) (af (qs x)) (bf (rs y)) t (qam x) (qbm y) ?_⟩
  simpa only [qaval x,qbval y] using zero

#print axioms assignmentTensor_commutes
#print axioms assigned_tensor_large_support_forces_losing
end
end PPTActivationEncoding
