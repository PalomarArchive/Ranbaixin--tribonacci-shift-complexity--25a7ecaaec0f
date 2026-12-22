module
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.Data.Finset.Max

@[expose] public section
/- Digits are stored units-first. A run on b :: w first reads w and then b. -/
namespace FibShift
open Nat
abbrev Word := List Bool
def last : Word → Bool
| [] => false
| b::_ => b

def OK : Word → Prop
| [] => True
| b::w => OK w ∧ (b = true → last w = false)

def digit (b : Bool) : ℕ := if b then 1 else 0
def ev : ℕ → Word → ℕ
| _, [] => 0
| i, b::w => digit b * fib i + ev (i+1) w
abbrev value := ev 2

structure Machine (n : ℕ) where
  start : Fin n
  step : Fin n → Bool → Option (Fin n)
  output : Fin n → Bool

variable {n : ℕ}
def run (A : Machine n) : Word → Option (Fin n)
| [] => some A.start
| b::w => (run A w).bind (fun q => A.step q b)

/-- Every valid padded input, including the empty word. On invalid words no condition is imposed. -/
def Generates {n : ℕ} (A : Machine n) (s : ℕ) : Prop :=
  ∀ w, OK w → ∃ q, run A w = some q ∧
    (A.output q = true ↔ (value w + s).zeckendorf.getLast? = some 2)

namespace Distribution
open Finset

noncomputable def states (s : ℕ) := sInf {n : ℕ | ∃ A : Machine n, Generates A s}

noncomputable def excess (s : ℕ) := states s - (s.greatestFib - 1)
noncomputable def counts (n j : ℕ) := ((Ico 2 n).filter (fun s => j ≤ excess s)).card
noncomputable def mass (X : ℕ) := ∑ s ∈ Ico 2 (X+1), excess s

/-- Exact counts and sums for all samples with at least one shift. -/
theorem all_prefixes (X : ℕ) (l : 2 ≤ X) :
    let K := X.greatestFib - 1
    (X+1 = fib (K+2) ∧
      (∀ j, 2 ≤ j → j ≤ K → counts (X+1) j + 2 = fib (K-j+4)) ∧
      mass X + 2*K + 1 = 2*(X-1) + fib (K+3)) ∨
    (∃ z : Word, OK z ∧ z.length = K-2 ∧ X+2+value z = fib (K+2) ∧
      (∀ j, 2 ≤ j → j ≤ K → counts (X+1) j + 3 + value (z.drop (j-2)) = fib (K-j+4)) ∧
      mass X + 3*(K-2) + ev 3 z + 5 =
        2*(X-1) + fib (K+3) + 2*(z.filter id).length) := by sorry

theorem outside (X j : ℕ) (l : 2 ≤ X) (hj : X.greatestFib-1 < j) :
    counts (X+1) j = 0 := by sorry

theorem cutoff_weights (k h : ℕ) (hk : 3 ≤ k) :
    (∃ X ∈ Ico (fib (k+1)) (fib (k+2)), ∃ z : Word, OK z ∧ z.length = k-2 ∧
        X + 2 + value z = fib (k+2) ∧ (z.filter id).length = h) ↔ 2*h+2 ≤ k := by sorry

end Distribution
end FibShift
