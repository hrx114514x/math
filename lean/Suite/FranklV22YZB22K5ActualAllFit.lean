import Suite.FranklV22YZB22K5ActualAllFitTo93
import Suite.FranklV22YZB22K5HighTailWhole
import Suite.FranklV22YZB22K5UpperExactP930To960Q700To705
import Suite.FranklV22YZB22K5UpperExactP930To960Q705To710
import Suite.FranklV22YZB22K5UpperExactP930To960Q710To715
import Suite.FranklV22YZB22K5UpperExactP930To960Q715To720
import Suite.FranklV22YZB22K5UpperExactP930To960Q720To725
import Suite.FranklV22YZB22K5UpperExactP930To960Q725To730
import Suite.FranklV22YZB22K5UpperExactP930To960Q730To735
import Suite.FranklV22YZB22K5UpperExactP930To960Q735To740
import Suite.FranklV22YZB22K5UpperExactP930To960Q740To745
import Suite.FranklV22YZB22K5UpperExactP930To960Q745To750
import Suite.FranklV22YZB22K5UpperExactP930To960Q750To755
import Suite.FranklV22YZB22K5UpperExactP930To960Q755To760
import Suite.FranklV22YZB22K5UpperExactP930To960Q760To765
import Suite.FranklV22YZB22K5UpperExactP930To960Q765To770
import Suite.FranklV22YZB22K5UpperExactP930To960Q770To775
import Suite.FranklV22YZB22K5UpperExactP930To960Q775To780
import Suite.FranklV22YZB22K5UpperExactP930To960Q780To785
import Suite.FranklV22YZB22K5UpperExactP930To960Q785To790
import Suite.FranklV22YZB22K5UpperExactP930To960Q790To795
import Suite.FranklV22YZB22K5UpperExactP930To960Q795To800
import Suite.FranklV22YZB22K5UpperExactP960To985Q700To705
import Suite.FranklV22YZB22K5UpperExactP960To985Q705To710
import Suite.FranklV22YZB22K5UpperExactP960To985Q710To715
import Suite.FranklV22YZB22K5UpperExactP960To985Q715To720
import Suite.FranklV22YZB22K5UpperExactP960To985Q720To725
import Suite.FranklV22YZB22K5UpperExactP960To985Q725To730
import Suite.FranklV22YZB22K5UpperExactP960To985Q730To735
import Suite.FranklV22YZB22K5UpperExactP960To985Q735To740
import Suite.FranklV22YZB22K5UpperExactP960To985Q740To745
import Suite.FranklV22YZB22K5UpperExactP960To985Q745To750
import Suite.FranklV22YZB22K5UpperExactP960To985Q750To755
import Suite.FranklV22YZB22K5UpperExactP960To985Q755To760
import Suite.FranklV22YZB22K5UpperExactP960To985Q760To765
import Suite.FranklV22YZB22K5UpperExactP960To985Q765To770
import Suite.FranklV22YZB22K5UpperExactP960To985Q770To775
import Suite.FranklV22YZB22K5UpperExactP960To985Q775To780
import Suite.FranklV22YZB22K5UpperExactP960To985Q780To785
import Suite.FranklV22YZB22K5UpperExactP960To985Q785To790
import Suite.FranklV22YZB22K5UpperExactP960To985Q790To795
import Suite.FranklV22YZB22K5UpperExactP960To985Q795To800
import Suite.FranklV22YZB22K5UpperExactP985To997Q700To705
import Suite.FranklV22YZB22K5UpperExactP985To997Q705To710
import Suite.FranklV22YZB22K5UpperExactP985To997Q710To715
import Suite.FranklV22YZB22K5UpperExactP985To997Q715To720
import Suite.FranklV22YZB22K5UpperExactP985To997Q720To725
import Suite.FranklV22YZB22K5UpperExactP985To997Q725To730
import Suite.FranklV22YZB22K5UpperExactP985To997Q730To735
import Suite.FranklV22YZB22K5UpperExactP985To997Q735To740
import Suite.FranklV22YZB22K5UpperExactP985To997Q740To745
import Suite.FranklV22YZB22K5UpperExactP985To997Q745To750
import Suite.FranklV22YZB22K5UpperExactP985To997Q750To755
import Suite.FranklV22YZB22K5UpperExactP985To997Q755To760
import Suite.FranklV22YZB22K5UpperExactP985To997Q760To765
import Suite.FranklV22YZB22K5UpperExactP985To997Q765To770
import Suite.FranklV22YZB22K5UpperExactP985To997Q770To775
import Suite.FranklV22YZB22K5UpperExactP985To997Q775To780
import Suite.FranklV22YZB22K5UpperExactP985To997Q780To785
import Suite.FranklV22YZB22K5UpperExactP985To997Q785To790
import Suite.FranklV22YZB22K5UpperExactP985To997Q790To795
import Suite.FranklV22YZB22K5UpperExactP985To997Q795To800

namespace FranklV22YZB22K5ActualAllFit
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem upper_P930To960 {p q : ℝ} (P : p∈Icc (0.93:ℝ) 0.96)
    (Q : q∈Icc (0.700:ℝ) 0.800) : GH5 q p < G sourceS q p := by
  by_cases qt0 : q ≤ (0.750:ℝ)
  · {
    by_cases qt1 : q ≤ (0.725:ℝ)
    · {
      by_cases qt2 : q ≤ (0.710:ℝ)
      · {
        by_cases qt3 : q ≤ (0.705:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q700To705.actual_K5_all_q_common_band P ⟨Q.1,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q705To710.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.715:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q710To715.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.720:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP930To960Q715To720.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP930To960Q720To725.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,qt1⟩
            }
          }
        }
      }
    · {
      by_cases qt2 : q ≤ (0.735:ℝ)
      · {
        by_cases qt3 : q ≤ (0.730:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q725To730.actual_K5_all_q_common_band P ⟨le_of_not_ge qt1,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q730To735.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.740:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q735To740.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.745:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP930To960Q740To745.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP930To960Q745To750.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,qt0⟩
            }
          }
        }
      }
    }
  · {
    by_cases qt1 : q ≤ (0.775:ℝ)
    · {
      by_cases qt2 : q ≤ (0.760:ℝ)
      · {
        by_cases qt3 : q ≤ (0.755:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q750To755.actual_K5_all_q_common_band P ⟨le_of_not_ge qt0,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q755To760.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.765:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q760To765.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.770:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP930To960Q765To770.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP930To960Q770To775.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,qt1⟩
            }
          }
        }
      }
    · {
      by_cases qt2 : q ≤ (0.785:ℝ)
      · {
        by_cases qt3 : q ≤ (0.780:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q775To780.actual_K5_all_q_common_band P ⟨le_of_not_ge qt1,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q780To785.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.790:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP930To960Q785To790.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.795:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP930To960Q790To795.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP930To960Q795To800.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,Q.2⟩
            }
          }
        }
      }
    }

theorem upper_P960To985 {p q : ℝ} (P : p∈Icc (0.96:ℝ) 0.985)
    (Q : q∈Icc (0.700:ℝ) 0.800) : GH5 q p < G sourceS q p := by
  by_cases qt0 : q ≤ (0.750:ℝ)
  · {
    by_cases qt1 : q ≤ (0.725:ℝ)
    · {
      by_cases qt2 : q ≤ (0.710:ℝ)
      · {
        by_cases qt3 : q ≤ (0.705:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q700To705.actual_K5_all_q_common_band P ⟨Q.1,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q705To710.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.715:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q710To715.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.720:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP960To985Q715To720.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP960To985Q720To725.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,qt1⟩
            }
          }
        }
      }
    · {
      by_cases qt2 : q ≤ (0.735:ℝ)
      · {
        by_cases qt3 : q ≤ (0.730:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q725To730.actual_K5_all_q_common_band P ⟨le_of_not_ge qt1,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q730To735.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.740:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q735To740.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.745:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP960To985Q740To745.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP960To985Q745To750.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,qt0⟩
            }
          }
        }
      }
    }
  · {
    by_cases qt1 : q ≤ (0.775:ℝ)
    · {
      by_cases qt2 : q ≤ (0.760:ℝ)
      · {
        by_cases qt3 : q ≤ (0.755:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q750To755.actual_K5_all_q_common_band P ⟨le_of_not_ge qt0,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q755To760.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.765:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q760To765.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.770:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP960To985Q765To770.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP960To985Q770To775.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,qt1⟩
            }
          }
        }
      }
    · {
      by_cases qt2 : q ≤ (0.785:ℝ)
      · {
        by_cases qt3 : q ≤ (0.780:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q775To780.actual_K5_all_q_common_band P ⟨le_of_not_ge qt1,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q780To785.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.790:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP960To985Q785To790.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.795:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP960To985Q790To795.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP960To985Q795To800.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,Q.2⟩
            }
          }
        }
      }
    }

theorem upper_P985To997 {p q : ℝ} (P : p∈Icc (0.985:ℝ) 0.997)
    (Q : q∈Icc (0.700:ℝ) 0.800) : GH5 q p < G sourceS q p := by
  by_cases qt0 : q ≤ (0.750:ℝ)
  · {
    by_cases qt1 : q ≤ (0.725:ℝ)
    · {
      by_cases qt2 : q ≤ (0.710:ℝ)
      · {
        by_cases qt3 : q ≤ (0.705:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q700To705.actual_K5_all_q_common_band P ⟨Q.1,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q705To710.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.715:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q710To715.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.720:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP985To997Q715To720.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP985To997Q720To725.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,qt1⟩
            }
          }
        }
      }
    · {
      by_cases qt2 : q ≤ (0.735:ℝ)
      · {
        by_cases qt3 : q ≤ (0.730:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q725To730.actual_K5_all_q_common_band P ⟨le_of_not_ge qt1,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q730To735.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.740:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q735To740.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.745:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP985To997Q740To745.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP985To997Q745To750.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,qt0⟩
            }
          }
        }
      }
    }
  · {
    by_cases qt1 : q ≤ (0.775:ℝ)
    · {
      by_cases qt2 : q ≤ (0.760:ℝ)
      · {
        by_cases qt3 : q ≤ (0.755:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q750To755.actual_K5_all_q_common_band P ⟨le_of_not_ge qt0,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q755To760.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.765:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q760To765.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.770:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP985To997Q765To770.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP985To997Q770To775.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,qt1⟩
            }
          }
        }
      }
    · {
      by_cases qt2 : q ≤ (0.785:ℝ)
      · {
        by_cases qt3 : q ≤ (0.780:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q775To780.actual_K5_all_q_common_band P ⟨le_of_not_ge qt1,qt3⟩
          }
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q780To785.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt2⟩
          }
        }
      · {
        by_cases qt3 : q ≤ (0.790:ℝ)
        · {
          exact FranklV22YZB22K5UpperExactP985To997Q785To790.actual_K5_all_q_common_band P ⟨le_of_not_ge qt2,qt3⟩
          }
        · {
          by_cases qt4 : q ≤ (0.795:ℝ)
          · {
            exact FranklV22YZB22K5UpperExactP985To997Q790To795.actual_K5_all_q_common_band P ⟨le_of_not_ge qt3,qt4⟩
            }
          · {
            exact FranklV22YZB22K5UpperExactP985To997Q795To800.actual_K5_all_q_common_band P ⟨le_of_not_ge qt4,Q.2⟩
            }
          }
        }
      }
    }

theorem actual_K5_all_fit {q p : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800)
    (P : p∈Ioc (0:ℝ) 1) : GH5 q p ≤ G sourceS q p := by
  by_cases A : p ≤ (0.93:ℝ)
  · exact FranklV22YZB22K5ActualAllFitTo93.actual_K5_all_fit_to_93 Q ⟨P.1,A⟩
  by_cases B : p ≤ (0.96:ℝ)
  · exact (upper_P930To960 ⟨le_of_not_ge A,B⟩ Q).le
  by_cases C : p ≤ (0.985:ℝ)
  · exact (upper_P960To985 ⟨le_of_not_ge B,C⟩ Q).le
  by_cases D : p ≤ (0.997:ℝ)
  · exact (upper_P985To997 ⟨le_of_not_ge C,D⟩ Q).le
  exact (FranklV22YZB22K5HighTailWhole.actual_K5_high_tail_all_fit ⟨le_of_not_ge D,P.2⟩ Q).le
end FranklV22YZB22K5ActualAllFit
#print axioms FranklV22YZB22K5ActualAllFit.actual_K5_all_fit
