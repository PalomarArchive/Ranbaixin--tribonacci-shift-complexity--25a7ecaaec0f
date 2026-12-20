module

public import Instances.Shift0
public import Instances.Shift1
public import Instances.Shift2
public import Instances.Shift3
public import Instances.Shift4
public import Instances.Shift5
public import Instances.Shift6
public import Instances.Shift7
public import Instances.Shift8
public import Instances.Shift9
public import Instances.Shift10
public import Instances.Shift11
public import Instances.Shift12
public import Instances.Shift13
public import Instances.Shift14
public import Instances.Shift15
public import Instances.Shift16
public import Instances.Shift17
public import Instances.Shift18
public import Instances.Shift19
public import Instances.Shift20
public import Instances.Shift21
public import Instances.Shift22
public import Instances.Shift23
public import Instances.Shift24
public import Instances.Shift25
public import Instances.Shift26
public import Instances.Shift27
public import Instances.Shift28
public import Instances.Shift29
public import Instances.Shift30
public import Instances.Shift31
public import Instances.Shift32
import Mathlib.Tactic.FinCases

namespace Tribonacci
open Letter

/-- The lengths of the substituted blocks are the standard Tribonacci digit weights. -/
public theorem numeral_weights : weight 0 = 1 ∧ weight 1 = 2 ∧ weight 2 = 4 ∧
    ∀ k, weight (k+3) = weight (k+2) + weight (k+1) + weight k := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro k
  simp [weight, block, subst]
  omega

/-- Exact state counts for all shifts from zero through thirty-two, on words of any length. -/
public theorem exact_first_33 (c : Fin 33) : Exact c.val (counts.getD c.val 0) := by
  fin_cases c
  · exact Shift0.exact_count
  · exact Shift1.exact_count
  · exact Shift2.exact_count
  · exact Shift3.exact_count
  · exact Shift4.exact_count
  · exact Shift5.exact_count
  · exact Shift6.exact_count
  · exact Shift7.exact_count
  · exact Shift8.exact_count
  · exact Shift9.exact_count
  · exact Shift10.exact_count
  · exact Shift11.exact_count
  · exact Shift12.exact_count
  · exact Shift13.exact_count
  · exact Shift14.exact_count
  · exact Shift15.exact_count
  · exact Shift16.exact_count
  · exact Shift17.exact_count
  · exact Shift18.exact_count
  · exact Shift19.exact_count
  · exact Shift20.exact_count
  · exact Shift21.exact_count
  · exact Shift22.exact_count
  · exact Shift23.exact_count
  · exact Shift24.exact_count
  · exact Shift25.exact_count
  · exact Shift26.exact_count
  · exact Shift27.exact_count
  · exact Shift28.exact_count
  · exact Shift29.exact_count
  · exact Shift30.exact_count
  · exact Shift31.exact_count
  · exact Shift32.exact_count

private theorem unique {c m n : Nat} (hm : Exact c m) (hn : Exact c n) : m = n := by
  obtain ⟨M, hM⟩ := hm.1
  obtain ⟨N, hN⟩ := hn.1
  exact le_antisymm (hm.2 _ N hN) (hn.2 _ M hM)

/-- Every minimal machine for shift fourteen has fewer states than one for shift thirteen. -/
public theorem strict_drop {m n : Nat} (hm : Exact 13 m) (hn : Exact 14 n) : n < m := by
  have h13 := unique hm Shift13.exact_count
  have h14 := unique hn Shift14.exact_count
  omega

end Tribonacci
