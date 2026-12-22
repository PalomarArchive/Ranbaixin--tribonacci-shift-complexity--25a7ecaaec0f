module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace FactorBound

variable {k m : ℕ} {A : Type}
abbrev Col (k : ℕ) := (Bool → Fin k) × Fin k

structure Query where
  pos : Bool → ℕ
  len : ℕ

def initial : Query := ⟨fun _ => 0,0⟩
def extend (q : Query) (d : Col k) : Query :=
  ⟨fun b => q.pos b * k + (d.1 b).val, q.len * k + d.2.val⟩

def equalAt (h : ℕ → A) (q : Query) : Prop :=
  ∀ i < q.len, h (q.pos false + i) = h (q.pos true + i)

def appendDigit (n : ℕ) (b : Fin k) := n*k+b.val
def Generates (h : ℕ → A) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → A) : Prop :=
  ∀ w, τ (List.foldl δ q w) = h (List.foldl appendDigit 0 w)

/-- The comparing automaton may omit transitions. -/
def accepts {n : ℕ} (s : Fin n) (f : Fin n → Col k → Option (Fin n))
    (out : Fin n → Bool) (w : List (Col k)) : Prop :=
  (w.foldl (fun u c => u.bind (fun a => f a c)) (some s)).any out = true

namespace PowerTests

def mark (p a : ℕ) : Bool := decide (p ∣ a)

end PowerTests
end FactorBound

namespace MarkerExact
open FactorBound FactorBound.PowerTests

/-- Six times the predicted number of residuals, including the constant
word and all small exponents. -/
def sixTimes (k s : ℕ) : ℤ :=
  let x : ℤ := s
  if s = 0 then 6
  else if s = 1 then 18
  else if k = 2 then
    if s = 2 then 72
    else if s = 3 then 306
    else if s = 4 then 924
    else 2*x^4 + 20*x^3 - 71*x^2 + 61*x + 12
  else if k = 3 then 2*x^4 + 26*x^3 + 7*x^2 - 65*x + 30
  else 2*x^4 + 26*x^3 + 7*x^2 - 41*x + 24

/-- Lower bound for every correct partial deterministic comparator. -/
theorem lower (k s : ℕ) (hk : 2 ≤ k) (r : ℕ)
    (start : Fin r) (f : Fin r → Col k → Option (Fin r)) (out : Fin r → Bool)
    (correct : ∀ w, accepts start f out w ↔
      equalAt (mark (k^s)) (w.foldl extend FactorBound.initial)) :
    sixTimes k s ≤ 6 * (r : ℤ) := by sorry

/-- A total deterministic comparator attaining the bound at every exponent. -/
theorem attain (k s : ℕ) (hk : 2 ≤ k) :
    ∃ (r : ℕ) (start : Fin r) (step : Fin r → Col k → Fin r) (out : Fin r → Bool),
      6 * (r : ℤ) = sixTimes k s ∧
      ∀ w : List (Col k), out (w.foldl step start) = true ↔
        equalAt (mark (k^s)) (w.foldl extend FactorBound.initial) := by sorry

end MarkerExact
