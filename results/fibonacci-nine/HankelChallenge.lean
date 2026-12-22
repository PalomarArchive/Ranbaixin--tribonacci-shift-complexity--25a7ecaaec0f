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

namespace ZeroExtension

def applyDigits {m : ℕ} (M : Bool → Fin m → Fin m → ℕ)
    (v : Fin m → ℕ) (w : Word) : Fin m → ℕ :=
  w.foldr (fun b u i => ∑ j, M b i j * u j) v

def score {m : ℕ} (M : Bool → Fin m → Fin m → ℕ)
    (v t : Fin m → ℕ) (w : Word) : ℕ :=
  ∑ i, t i * applyDigits M v w i

/-- The digit string encodes the shift. Its value on invalid strings is fixed to zero. -/
def Represents {m : ℕ} (M : Bool → Fin m → Fin m → ℕ) (v t : Fin m → ℕ) : Prop :=
  ∀ w, (OK w → IsLeast {n : ℕ | ∃ A : Machine n, Generates A (value w)} (score M v t w)) ∧
    (¬ OK w → score M v t w = 0)

def Dimensions : Set ℕ :=
  {m | ∃ (M : Bool → Fin m → Fin m → ℕ) (v t : Fin m → ℕ), Represents M v t}

/-- The least nonnegative integer matrix dimension, including the illegal-word rule. -/
theorem minimal_dimension : IsLeast Dimensions 9 := by sorry

end ZeroExtension
end FibShift
