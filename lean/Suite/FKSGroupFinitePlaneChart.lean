import Suite.FKSEqualityBoundaryPlane

namespace FKS
namespace FinitePlaneChart
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Affine coordinates, plus one point for each finite slope and one
vertical infinity point. The same datatype parametrizes lines. -/
abbrev Datum (K : Type) := (K×K) ⊕ Option K

def incident (p l : Datum K) : Prop :=
  match p,l with
  | .inl (a,b), .inl (m,c) => m*a+c=b
  | .inl (a,_), .inr (some u) => a=u
  | .inl _, .inr none => False
  | .inr (some a), .inl (m,_) => a=m
  | .inr none, .inl _ => False
  | .inr none, .inr (some _) => True
  | .inr (some _), .inr (some _) => False
  | .inr _, .inr none => True

/-- Actual finite sets of incident points; computations require only
finite enumeration of one field coordinate per line. -/
def line (l : Datum K) : Finset (Datum K) :=
  match l with
  | .inl (m,c) => insert (.inr (some m))
      (Finset.univ.image (fun a : K => .inl (a,m*a+c)))
  | .inr (some a) => insert (.inr none)
      (Finset.univ.image (fun b : K => .inl (a,b)))
  | .inr none => Finset.univ.image Sum.inr

theorem mem_line (p l : Datum K) : p∈line l ↔ incident p l := by
  rcases l with ⟨m,c⟩|(_|u) <;> rcases p with ⟨a,b⟩|(_|v) <;>
    simp [line,incident,Finset.mem_image,eq_comm]

theorem rank (l : Datum K) : (line l).card=Fintype.card K+1 := by
  rcases l with ⟨m,c⟩|(_|u)
  · have hInj : Function.Injective (fun a : K => (Sum.inl (a,m*a+c) : Datum K)) := by
      intro a b H
      exact congrArg Prod.fst (Sum.inl.inj H)
    have H : (Sum.inr (some m) : Datum K)∉(Finset.univ.image (fun a : K => .inl (a,m*a+c))) := by simp
    simp only [line]
    rw [Finset.card_insert_of_not_mem H,Finset.card_image_of_injective _ hInj,Finset.card_univ]
  · simp [line,Finset.card_image_of_injective _ Sum.inr_injective,Fintype.card_option,add_comm]
  · have hInj : Function.Injective (fun b : K => (Sum.inl (u,b) : Datum K)) := by
      intro a b H
      exact congrArg Prod.snd (Sum.inl.inj H)
    have H : (Sum.inr none : Datum K)∉(Finset.univ.image (fun b : K => .inl (u,b))) := by simp
    simp only [line]
    rw [Finset.card_insert_of_not_mem H,Finset.card_image_of_injective _ hInj,Finset.card_univ]

def dual (p : Datum K) : Datum K :=
  match p with
  | .inl (a,b) => .inl (a,-b)
  | .inr d => .inr d

theorem dual_involutive : Function.Involutive (dual (K:=K)) := by
  intro p
  rcases p with ⟨a,b⟩|d <;> simp [dual]

theorem dual_incident (p l : Datum K) : incident p l ↔ incident (dual l) (dual p) := by
  rcases p with ⟨a,b⟩|(_|v) <;> rcases l with ⟨m,c⟩|(_|u) <;>
    simp [incident,dual,eq_comm]
  constructor <;> intro H <;> linear_combination -H

theorem incident_row (p : Datum K) :
    vertexRow (line (K:=K)) p = (line (dual p)).image dual := by
  classical
  ext l
  simp only [vertexRow,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,mem_line]
  constructor
  · intro H
    exact ⟨dual l,(dual_incident p l).mp H,dual_involutive l⟩
  · rintro ⟨d,hd,rfl⟩
    have H := (dual_incident d (dual p)).mp hd
    rw [dual_involutive] at H
    exact H

theorem vertex_degree (p : Datum K) : (vertexRow (line (K:=K)) p).card=Fintype.card K+1 := by
  rw [incident_row,Finset.card_image_of_injective _ dual_involutive.injective,rank]

#print axioms rank
#print axioms vertex_degree
end
end FinitePlaneChart
end FKS
