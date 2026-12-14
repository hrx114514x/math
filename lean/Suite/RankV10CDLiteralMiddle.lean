import Suite.RankV10CDMiddleSupported
import Suite.RankMatrixGram

namespace PPTRank.CDChain
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000

abbrev Second (N : ℕ) := Option (Fin N ⊕ Fin 2)
abbrev In (N : ℕ) := Fin 5 × Second N

def secMid {N : ℕ} (j : Fin N) : Second N := some (.inl j)

/-- The J₃ coordinates of the two actual mixed columns from (76),
where the middle path length is N = n−3. -/
def literalTailMid {N : ℕ} (t : Fin 3) (i : Fin N) : ℂ :=
  if t=2 then (if i.val+1=N-2 ∨ i.val+1=N-1 then 1 else 0)
  else (if i.val+1=N then 1 else 0)

def literalTailStart (N : ℕ) (t : Fin 3) : ℂ := if t=2 ∧ N=2 then 1 else 0

def cd0 (N : ℕ) : Second N→R N→ℂ
  | none => col0Start N
  | some (.inl i) => col0Mid i
  | some (.inr _) => 0

def cd2 (N : ℕ) : Second N→R N→ℂ
  | none => col2Start N (literalTailStart N)
  | some (.inl i) => col2Mid literalTailMid i
  | some (.inr j) => fun r =>
    match r with
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr t) => if t=2 ∨ (t=1 ∧ j=1) then 1 else 0

def literal02 {N : ℕ} (other : Fin 5→Second N→R N→ℂ) :
    Matrix (R N) (In N) ℂ :=
  fun r p => if p.1=0 then cd0 N p.2 r else if p.1=2 then cd2 N p.2 r else other p.1 p.2 r

theorem literal02_col0 {N : ℕ} (other : Fin 5→Second N→R N→ℂ) (b : Second N) :
    (fun r=>literal02 other r (0,b))=cd0 N b := by
  funext r
  simp [literal02]

theorem literal02_col2 {N : ℕ} (other : Fin 5→Second N→R N→ℂ) (b : Second N) :
    (fun r=>literal02 other r (2,b))=cd2 N b := by
  funext r
  simp [literal02]

theorem actual_matrix_form_eq {N : ℕ} (C : Matrix (R N) (In N) ℂ) (H : Full N)
    (i j : In N) : (Cᴴ*H*C) i j =
      form H (fun r=>C r i) (fun r=>C r j) := by
  rw [Matrix.mul_assoc]
  rfl

/-- In the genuine CD (0,2) column geometry, full equality of the two
partial-transposed perturbations implies scalarity of the whole
middle block as soon as block separation is available. Only the
unneeded first-leg rows 1,3,4 are left arbitrary here. -/
theorem literal_cd02_scalar_middle {N : ℕ} (other : Fin 5→Second N→R N→ℂ)
    (H G : Full N) (sH : Separated H) (sG : Separated G)
    (K : partialFirst ((literal02 other)ᴴ * H * literal02 other)=
          (literal02 other)ᴴ * G * literal02 other) :
    let c := (H *ᵥ col0Start N) (.inr (.inl 0))
    mid H=c • (1:Mid N) ∧ mid G=c • (1:Mid N) := by
  have cross (a a' : Fin 5) (b b' : Second N) :
      form H (fun r=>literal02 other r (a',b)) (fun r=>literal02 other r (a,b')) =
      form G (fun r=>literal02 other r (a,b)) (fun r=>literal02 other r (a',b')) := by
    have t := congrFun (congrFun K (a,b)) (a',b')
    change ((literal02 other)ᴴ*H*literal02 other) (a',b) (a,b') =
      ((literal02 other)ᴴ*G*literal02 other) (a,b) (a',b') at t
    rwa [actual_matrix_form_eq,actual_matrix_form_eq] at t
  apply cd_middle_from_supported_perturbation H G sH sG literalTailMid (literalTailStart N)
  · intro i j
    simpa only [literal02_col0,secMid,cd0] using cross 0 0 (secMid i) (secMid j)
  · intro i j
    simpa only [literal02_col0,literal02_col2,secMid,cd0,cd2] using cross 0 2 (secMid i) (secMid j)
  · intro i
    simpa only [literal02_col0,literal02_col2,secMid,cd0,cd2] using cross 0 2 (secMid i) none

end PPTRank.CDChain

#print axioms PPTRank.CDChain.literal_cd02_scalar_middle

