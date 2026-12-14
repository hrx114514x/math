import Suite.FranklV22YZExteriorTransfer

namespace FranklV22YZMarkPrices
open Finset

def HN (n : ℕ) (x : ℚ) : ℚ :=
  ∑ i∈range n,(1-(1-2*x)^(2*(i+1)))/(2*(i+1:ℚ)*(2*(i+1:ℚ)-1))
def dN (n : ℕ) : ℚ :=
  2*(∑ i∈range n,1/(2*(i+1:ℚ)-1))
def bN (n : ℕ) (c : ℚ) : ℚ := HN n (c^3)/c^3
def U : ℚ := 0.925
def rE (ε : ℚ) : ℚ := (U+ε-2*U*ε)/(1-U*ε)
def price (ε c : ℚ) (n : ℕ) : ℚ :=
  (dN n+bN n c)/8*(c+(1-c)^2/3)*
    (U*(1-U)/(2*(c-U))+rE ε*(1-rE ε)/(c-rE ε))

/-- Direct rational verification of the four actual mark-price
upper bounds printed in Proposition B.3 Step 4 of YZ v1. -/
theorem mark_prices :
    price 0.020 0.9342 8 ≤ 6.121807717454 ∧
    price 0.005 0.9350 8 ≤ 5.597803213560 ∧
    price 0.034 0.9330 3 ≤ 5.503908474799 ∧
    price 0.055 0.9328 1 ≤ 3.800556820648 := by native_decide

theorem remainder_price :
    (257363/27800:ℚ)-2.47-0.97*6.121807717454>0.84950838 := by norm_num

theorem endpoint_coefficient_enclosures :
    FranklV22YZExteriorTransfer.BE≥8.977524857000 ∧
    (9.55+FranklV22YZExteriorTransfer.σ+0.12875)*0.00110+
      FranklV22YZExteriorTransfer.GE-FranklV22YZExteriorTransfer.BE*0.21576≥0.003974534748 ∧
    (9.55+FranklV22YZExteriorTransfer.σ+0.12875)*0.00110+
      FranklV22YZExteriorTransfer.GE-FranklV22YZExteriorTransfer.BE*0.215668≥0.004800467035 ∧
    9.55*0.2224-(9.55+FranklV22YZExteriorTransfer.σ)*0.192≥0.203888920863 := by
  norm_num [FranklV22YZExteriorTransfer.BE,FranklV22YZExteriorTransfer.GE,
    FranklV22YZExteriorTransfer.T₀,FranklV22YZExteriorTransfer.σ,
    FranklV22YZExteriorTransfer.a,FranklV22YZExteriorTransfer.γ]

end FranklV22YZMarkPrices
#print axioms FranklV22YZMarkPrices.mark_prices
