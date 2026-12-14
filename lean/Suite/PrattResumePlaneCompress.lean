import Suite.PrattResumePlaneTreeRuns
namespace Pratt

/-- Maximal-run description of a plane forest; each first edge now
    carries the number of original edges in its directed run. -/
inductive RunForest where
  | empty
  | branch (length : ℕ) (children siblings : RunForest)

def RunForest.edges : RunForest → ℕ
  | .empty => 0
  | .branch d a b => d+a.edges+b.edges

def RunForest.roots : RunForest → ℕ
  | .empty => 0
  | .branch _ _ b => 1+b.roots

def RunForest.segments : RunForest → ℕ
  | .empty => 0
  | .branch _ a b => 1+a.segments+b.segments

def growRun (a b : RunForest) : RunForest :=
  match a with
  | .branch d c .empty => .branch (1+d) c b
  | a => .branch 1 a b

def PlaneForest.compress : PlaneForest → RunForest
  | .empty => .empty
  | .branch a b => growRun a.compress b.compress

private theorem grow_roots (A B : RunForest) :
    (growRun A B).roots=1+B.roots := by cases A with
  | empty => rfl
  | branch d x y => cases y <;> rfl

private theorem grow_edges (A B : RunForest) :
    (growRun A B).edges=1+A.edges+B.edges := by cases A with
  | empty => rfl
  | branch d x y => cases y <;> simp [growRun,RunForest.edges] <;> omega

private theorem grow_segments (A B : RunForest) :
    (growRun A B).segments=(if A.roots=1 then 0 else 1)+A.segments+B.segments := by
  cases A with
  | empty => rfl
  | branch d x y => cases y <;> simp [growRun,RunForest.segments,RunForest.roots]

theorem PlaneForest.compress_roots (f : PlaneForest) : f.compress.roots=f.roots := by
  induction f with
  | empty => rfl
  | branch a b _ hb => simp [PlaneForest.compress,PlaneForest.roots,grow_roots,hb]

theorem PlaneForest.compress_edges (f : PlaneForest) : f.compress.edges=f.nodes := by
  induction f with
  | empty => rfl
  | branch a b ha hb => simp [PlaneForest.compress,PlaneForest.nodes,grow_edges,ha,hb]

theorem PlaneForest.compress_segments (f : PlaneForest) :
    f.compress.segments=f.runStarts := by
  induction f with
  | empty => rfl
  | branch a b ha hb =>
    rw [PlaneForest.compress,grow_segments,a.compress_roots,ha,hb]
    unfold PlaneForest.runStarts
    simp only [PlaneForest.roots,PlaneForest.internalStarts]
    by_cases h : a.roots=1
    · rw [if_pos h,if_neg (by omega : ¬2≤ a.roots)]
      omega
    · rw [if_neg h]
      by_cases hh : 2≤ a.roots
      · rw [if_pos hh]
        omega
      · rw [if_neg hh]
        omega

theorem pratt_plane_maximal_run_compression (f : PlaneForest) :
    f.compress.edges=f.nodes ∧ f.compress.segments≤2*f.leaves :=
  ⟨f.compress_edges,by rw [f.compress_segments]; have H:=pratt_plane_shape_runs_le f; omega⟩

#print axioms pratt_plane_maximal_run_compression
end Pratt
