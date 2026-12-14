import Suite.FranklV22ShiftVertexWeights

namespace FranklV22ShiftVertexScore
open FranklV10ShiftMesh FranklV22ShiftMeshTables FranklV22ShiftMeshReplay FranklV22ShiftMeshReplaySound
open FranklV22ShiftVertexWeights

def pairA (i j : ℕ) : ℚ := (mesh j-s)/(mesh j-mesh i)
def pairB (i j : ℕ) : ℚ := 1-pairA i j
def triP (i j k : ℕ) : ℚ := (mesh j-mesh k)/(mesh j-mesh i)
def triQ (i j k : ℕ) : ℚ := 1-triP i j k
def triGap (i j k : ℕ) : ℚ := H k-triP i j k*H i-triQ i j k*H j
def outerEntropy (i j : ℕ) : ℚ := pairA i j*H i+pairB i j*H j
def triCenter (i j k : ℕ) : ℚ := (floorE-outerEntropy i j)/triGap i j k

theorem pair_score {i j : ℕ} (hi : i<69) (hj : j<69) (hb : bracket i j=true)
    (he : floorE≤outerEntropy i j) :
    (-0.003596:ℚ)<score [(i,pairA i j),(j,pairB i j)] := by
  have hh := (pair_triangle_test hi hj).1
  unfold pairTest at hh
  simp only [hb,if_true] at hh
  change (if floorE≤outerEntropy i j then
    decide ((-0.003596:ℚ)<score [(i,pairA i j),(j,pairB i j)]) else true)=true at hh
  rw [if_pos he] at hh
  exact of_decide_eq_true hh

theorem triple_score {i j k : ℕ} (hi : i<69) (hj : j<69) (hk : k<69)
    (hb : bracket i j=true) (ho : i<k ∧ k<j) (he : outerEntropy i j<floorE)
    (h₁ : 0≤pairA i j-triP i j k*triCenter i j k)
    (h₂ : 0≤pairB i j-triQ i j k*triCenter i j k) :
    (-0.003528:ℚ)<score [(i,pairA i j-triP i j k*triCenter i j k),
      (k,triCenter i j k),(j,pairB i j-triQ i j k*triCenter i j k)] := by
  have hg := actual_three_node_gap hi hj hk hb ho
  change 0<triGap i j k at hg
  have hh := (pair_triangle_test hi hj).2 k hk
  unfold triangleTest at hh
  simp only [hb,decide_eq_true ho,Bool.and_self,if_true] at hh
  change (if outerEntropy i j<floorE then
    if triGap i j k≤0 then false else
    if 0≤pairA i j-triP i j k*triCenter i j k ∧ 0≤pairB i j-triQ i j k*triCenter i j k then
      decide ((-0.003528:ℚ)<score [(i,pairA i j-triP i j k*triCenter i j k),
          (k,triCenter i j k),(j,pairB i j-triQ i j k*triCenter i j k)]) else true
    else true)=true at hh
  rw [if_pos he,if_neg (not_le.mpr hg),if_pos ⟨h₁,h₂⟩] at hh
  exact of_decide_eq_true hh

end FranklV22ShiftVertexScore
#print axioms FranklV22ShiftVertexScore.pair_score
#print axioms FranklV22ShiftVertexScore.triple_score
