from pathlib import Path
from fractions import Fraction as F
from math import lcm, gcd
from functools import reduce
import csv,sys
src=Path(sys.argv[1] if len(sys.argv)>1 else "data/glued-5-5.csv")
X=[[int(v) for v in r] for r in csv.reader(src.open())]
assert len(X)==25 and all(len(r)==25 for r in X)
def lab(i,j): return j//5*5+i%5,i//5*5+j%5
XP=[[X[a][b] for j in range(25) for a,b in [lab(i,j)]] for i in range(25)]
def piv(A):
 R=[list(map(F,r)) for r in A]; p=[]
 for i in range(len(A)):
  d=R[i][i]
  if d==0:
   assert all(v==0 for v in R[i]); continue
  assert d>0
  c=[R[j][i]/d for j in range(len(A))]
  p.append(i)
  R=[[R[j][k]-d*c[j]*c[k] for k in range(len(A))] for j in range(len(A))]
 return p
def inverse(A, mod=None):
 n=len(A)
 R=[([F(x) for x in r] if mod is None else [int(x)%mod for x in r])+[int(i==j) for j in range(n)] for i,r in enumerate(A)]
 for i in range(n):
  k=next(k for k in range(i,n) if R[k][i])
  R[i],R[k]=R[k],R[i]
  q=1/R[i][i] if mod is None else pow(R[i][i],-1,mod)
  R[i]=[x*q if mod is None else x*q%mod for x in R[i]]
  for j,r in enumerate(R):
   if i!=j:
    v=r[i]
    R[j]=[a-v*b if mod is None else (a-v*b)%mod for a,b in zip(r,R[i])]
 return [r[n:] for r in R]
p,pp=piv(X),piv(XP)
assert len(p)==len(pp)==9
U=[[r[i] for i in p] for r in X]
R=inverse([U[i] for i in p])
W=[[r[p.index(j)] if j in p else F(0) for j in range(25)] for r in R]
assert all(sum(W[a][i]*U[i][b] for i in range(25))==(a==b) for a in range(9) for b in range(9))
WX=[[sum(W[a][i]*X[i][j] for i in range(25)) for j in range(25)] for a in range(9)]
assert all(sum(U[i][a]*WX[a][j] for a in range(9))==X[i][j] for i in range(25) for j in range(25))
V=[[r[i] for i in pp] for r in XP]
RI=inverse([V[i] for i in pp])
K=[]
for j in range(25):
 if j in pp: continue
 r=[F(i==j) if i not in pp else -sum(V[j][k]*RI[k][pp.index(i)] for k in range(9)) for i in range(25)]
 d=lcm(*(v.denominator for v in r)); r=[int(d*v) for v in r]; g=reduce(gcd,r); r=[v//g for v in r]
 assert all(sum(r[i]*XP[i][h] for i in range(25))==0 for h in range(25))
 K.append(r)
q=1009
G=[]; chosen=[]
for k in range(16):
 for j in range(25):
  row=[sum(K[k][i]*U[a][r]*U[b][s] for i in range(25) for a,b in [lab(i,j)]) for r in range(9) for s in range(9)]
  residual=[v%q for v in row]
  for h,e in G:
   v=residual[h]
   if v: residual=[(x-v*y)%q for x,y in zip(residual,e)]
  if any(residual):
   h=next(h for h,v in enumerate(residual) if v); w=pow(residual[h],-1,q)
   G.append((h,[w*v%q for v in residual]))
   chosen.append((k,j,row))
print("piv",p,pp,"left constraint rank",len(chosen))
assert len(chosen)==80
assert WX[0][p[0]]==1
h00=sum(WX[0][i]*W[0][i] for i in range(25))
assert h00!=0
A=[r for _,_,r in chosen]+[[int(i==0) for i in range(81)]]
AI=inverse(A,q)
assert all(sum(AI[i][k]*A[k][j] for k in range(81))%q==(i==j) for i in range(81) for j in range(81))
def row(r):
 return '#['+', '.join(str(x.numerator) if isinstance(x,F) and x.denominator==1 else
  f'({x.numerator}/{x.denominator})' if isinstance(x,F) else str(x) for x in r)+']'
def matrix(M): return '#[\n  '+',\n  '.join(map(row,M))+'\n]'
def pairs(ps): return '#['+', '.join(f'({k}, {j})' for k,j,_ in ps)+']'
lean=Path(sys.argv[2] if len(sys.argv)>2 else 'Suite')
preamble="""import Suite.Glue55
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace LeanSuite.Glue55
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev A25 := Fin 25
abbrev A9 := Fin 9
abbrev A16 := Fin 16
abbrev HIdx := A9 × A9

def intTab (n m : Nat) (data : Array (Array ℤ)) : Matrix (Fin n) (Fin m) ℤ :=
  fun i j => (data[i.val]?.getD #[])[j.val]?.getD 0

"""
data=(
f'def UZ : Matrix A25 A9 ℤ := intTab 25 9 {matrix(U)}\n\n'
+f'def KZ : Matrix A16 A25 ℤ := intTab 16 25 {matrix(K)}\n\n'
+f'def WQ : Matrix A9 A25 ℚ := tab 9 25 {matrix(W)}\n\n'
+f'def constraints : Array (A16 × A25) := {pairs(chosen)}\n\n'
)
(lean/'Glue55ExtremeData.lean').write_text(preamble+data+"""end LeanSuite.Glue55
""")
invPrelude="""import Init

namespace LeanSuite.Glue55
set_option maxHeartbeats 0
set_option maxRecDepth 10000

"""
def encode_rows(M):
 return '#[' + ',\n'.join('"' + ''.join(f'{v%q:04d}' for v in r) + '"' for r in M) + ']'
encoded=encode_rows(AI)
encoded_cert=encode_rows(A)
decode = '''def unpackModRow (s : String) : Array Int :=
  let v := s.toList.toArray
  (Array.range 81).map fun j =>
    let a := fun k => ((v[j*4+k]?.getD '0').toNat - 48)
    Int.ofNat (1000*a 0+100*a 1+10*a 2+a 3)
'''
(lean/'Glue55ExtremeInv.lean').write_text(invPrelude+f'def packedInverse : Array String := {encoded}\n\ndef packedCertificate : Array String := {encoded_cert}\n\n'+decode+
    'def inverseModData : Array (Array Int) := packedInverse.map unpackModRow\ndef certificateModData : Array (Array Int) := packedCertificate.map unpackModRow\n\nend LeanSuite.Glue55\n')
print("anchor",h00,"max coefficient",max(abs(x) for r in A for x in r))
