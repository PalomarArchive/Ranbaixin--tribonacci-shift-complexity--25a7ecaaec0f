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

theorem bounds (k s : ℕ) (hk : 2 ≤ k) (hs : s ∈ Ico (fib (k+1)) (fib (k+2))) :
    k+2 ≤ states s ∧ states s ≤ 2*k := by sorry

theorem endpoints (k : ℕ) (hk : 2 ≤ k) :
    (∃ s ∈ Ico (fib (k+1)) (fib (k+2)), states s = k+2) ∧
    states (fib (k+2)-1) = 2*k := by sorry

theorem last_iff (k s : ℕ) (hk : 2 ≤ k) (hs : s ∈ Ico (fib (k+1)) (fib (k+2))) :
    states s = 2*k ↔ s = fib (k+2)-1 := by sorry

theorem tail (k j : ℕ) (hj : 2 ≤ j) (le : j ≤ k) :
    ((Ico (fib (k+1)) (fib (k+2))).filter (fun s => k+j ≤ states s)).card =
    fib (k-j+2) := by sorry

theorem frequency (k j : ℕ) (hj : 2 ≤ j) (lt : j < k) :
    ((Ico (fib (k+1)) (fib (k+2))).filter (fun s => states s = k+j)).card =
    fib (k-j) := by sorry

theorem total (k : ℕ) (hk : 2 ≤ k) :
    (∑ s ∈ Ico (fib (k+1)) (fib (k+2)), states s) + 2 =
    (k+2)*fib k + fib (k+1) := by sorry

end Distribution
end FibShift
