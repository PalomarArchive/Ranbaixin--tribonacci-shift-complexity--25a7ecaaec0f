module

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

/-- The actual minimum over partial machines for each shift. -/
theorem exact_msd (s : ℕ) (hs : 2 ≤ s) :
    let k := s.greatestFib - 1
    let d := fib (k+2) - 1 - s
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A s}
      (k + d.zeckendorf.getLast?.getD k) := by sorry

/-- The two small shifts, including the obstruction to extending the formula to 1. -/
theorem small_msd :
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A 0} 2 ∧
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A 1} 3 := by sorry

def act (M : Bool → Fin 10 → Fin 10 → ℕ) (v : Fin 10 → ℕ) (w : Word) : Fin 10 → ℕ :=
  w.foldr (fun b u i => ∑ j, M b i j * u j) v


/-- A nonnegative ten-dimensional representation, including every leading-zero padding. -/
theorem fibonacci_regular :
    ∃ (M : Bool → Fin 10 → Fin 10 → ℕ) (v t : Fin 10 → ℕ),
      ∀ w, OK w → IsLeast {n : ℕ | ∃ A : Machine n, Generates A (value w)}
        (∑ j, t j * act M v w j) := by sorry
/-- Requiring that every illegal word have undefined run leaves every minimum unchanged. -/
theorem exact_domain (s : ℕ) :
    ∃ n : ℕ, IsLeast {k : ℕ | ∃ A : Machine k, Generates A s} n ∧
      IsLeast {k : ℕ | ∃ A : Machine k, Generates A s ∧ ∀ w, ¬ OK w → run A w = none} n := by sorry

def expandFib (w : Word) : Word :=
  w.flatMap (fun b => if b then [false] else [false,true])

def fibPrefix (r : ℕ) : Word := (expandFib^[r]) [false]

/-- Every finite iterate of 0 → 01, 1 → 0 agrees with the digit definition. -/
theorem morphic_word (r : ℕ) :
    (fibPrefix r).length = fib (r+2) ∧
    ∀ i : ℕ, i < fib (r+2) →
      (fibPrefix r)[i]? = some (decide (i.zeckendorf.getLast? = some 2)) := by sorry
end FibShift
