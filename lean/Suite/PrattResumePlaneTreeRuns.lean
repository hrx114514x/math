import Suite.PrattResumePlaneTreeCode

namespace Pratt

def PlaneForest.roots : PlaneForest → ℕ
  | .empty => 0
  | .branch _ b => 1+b.roots

def PlaneForest.leaves : PlaneForest → ℕ
  | .empty => 0
  | .branch a b => if a.roots=0 then 1+b.leaves else a.leaves+b.leaves

def PlaneForest.branchVertices : PlaneForest → ℕ
  | .empty => 0
  | .branch a b => (if 2≤ a.roots then 1 else 0)+a.branchVertices+b.branchVertices

/-- Number of starts at nonimplicit branching vertices, not at the implicit root. -/
def PlaneForest.internalStarts : PlaneForest → ℕ
  | .empty => 0
  | .branch a b => (if 2≤ a.roots then a.roots else 0)+a.internalStarts+b.internalStarts

/-- Starts of maximal nonbranching directed paths, each with its first edge. -/
def PlaneForest.runStarts (f : PlaneForest) : ℕ :=
  f.roots+f.internalStarts

theorem PlaneForest.run_starts_identity (f : PlaneForest) :
    f.runStarts=f.leaves+f.branchVertices := by
  unfold PlaneForest.runStarts
  induction f with
  | empty => rfl
  | branch a b ha hb =>
    simp only [PlaneForest.roots,PlaneForest.internalStarts,PlaneForest.leaves,
      PlaneForest.branchVertices]
    by_cases ha0 : a.roots=0
    · rw [if_pos ha0,if_neg (by omega : ¬2≤ a.roots),if_neg (by omega : ¬2≤ a.roots)]
      have E : a=.empty := by cases a with
        | empty => rfl
        | branch x y => simp [PlaneForest.roots] at ha0
      rw [E]
      simp only [PlaneForest.internalStarts,PlaneForest.branchVertices]
      omega
    · rw [if_neg ha0]
      by_cases ha2 : 2≤ a.roots
      · rw [if_pos ha2,if_pos ha2]; omega
      · rw [if_neg ha2,if_neg ha2]; omega

theorem PlaneForest.branches_le_leaves_sub_roots (f : PlaneForest) :
    f.branchVertices+f.roots≤f.leaves := by
  induction f with
  | empty => decide
  | branch a b ha hb =>
    simp only [PlaneForest.roots,PlaneForest.leaves,PlaneForest.branchVertices]
    by_cases ha0 : a.roots=0
    · rw [if_pos ha0,if_neg (by omega : ¬2≤ a.roots)]
      have E : a=.empty := by cases a with
        | empty => rfl
        | branch x y => simp [PlaneForest.roots] at ha0
      rw [E]
      simp only [PlaneForest.branchVertices]
      omega
    · rw [if_neg ha0]
      by_cases ha2 : 2≤ a.roots
      · rw [if_pos ha2]; omega
      · rw [if_neg ha2]; omega

theorem pratt_plane_shape_runs_le (f : PlaneForest) :
    f.runStarts+f.roots≤2*f.leaves := by
  rw [f.run_starts_identity]
  have H := f.branches_le_leaves_sub_roots
  omega

#print axioms pratt_plane_shape_runs_le
end Pratt
