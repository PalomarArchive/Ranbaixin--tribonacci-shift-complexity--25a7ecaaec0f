module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section
namespace PeriodPeel

def lastHit (test : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if test (n+1) then n+1 else lastHit test n

def acceptable (test : ℕ → Bool) (k p f : ℕ) : Bool :=
  if f ∣ k then if f ∣ p then test (p / f) else false else false

def strip (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, p => p
  | k+1, p => strip test k (p / lastHit (acceptable test (k+1) p) (k+1))

def period (M : ℕ) (test : ℕ → Bool) : ℕ :=
  strip test M M.factorial

def onset (test : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => if test t then onset test t else t+1

def solve (M T : ℕ) (eqb : ℕ → ℕ → Bool) : ℕ × ℕ :=
  let p := period M (fun e => eqb T (T+e))
  (onset (fun i => eqb i (i+p)) T, p)

abbrev Compare := ℕ → ℕ → Bool

/-- A function of a comparison oracle can be evaluated with at most r
    adaptive queries, each at (i,j) with i ≤ T and i ≤ j ≤ i+N. -/
inductive Queries (T N : ℕ) : ℕ → (Compare → ℕ × ℕ) → Prop where
  | pure (r : ℕ) (a : ℕ × ℕ) : Queries T N r (fun _ => a)
  | step {r i j : ℕ} {k : Bool → Compare → ℕ × ℕ}
      (left : i ≤ T) (ordered : i ≤ j) (right : j ≤ i + N)
      (next : ∀ b, Queries T N r (k b)) :
      Queries T N (r+1) (fun eqb => k (eqb i j) eqb)
  | weaken {r s : ℕ} {f : Compare → ℕ × ℕ} (h : Queries T N r f) (le : r ≤ s) :
      Queries T N s f

end PeriodPeel

namespace NP13.Table
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev T (V : Type) := Finset (V × V)

def unit (V : Type) [Fintype V] [DecidableEq V] : T V :=
  Finset.univ.filter fun p => p.1 = p.2

def mul (A B : T V) : T V :=
  Finset.univ.filter fun p => ∃ z, (p.1,z) ∈ A ∧ (z,p.2) ∈ B

def fast (A : T V) (n : ℕ) : T V :=
  if hz : n = 0 then unit V else
  let r := fast A (n/2)
  let s := mul r r
  if n%2 = 0 then s else mul A s
termination_by n
decreasing_by omega

end NP13.Table

namespace NP13
open Table
variable {Q B : Type} {k : ℕ}

def At (φ : Q → List Q) (h : Q → B) (i : ℕ) (x y : Q) : Prop :=
  (((fun w : List Q => w.flatMap φ)^[i]) [x]).map h = (((fun w : List Q => w.flatMap φ)^[i]) [y]).map h

section
variable (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B)

def column (x : Q) (d : Fin k) : Q :=
  (φ x).get (Fin.cast (u x).symm d)

variable [Fintype Q] [DecidableEq Q]

def edges : T (Q × Q) :=
  Finset.univ.filter fun e => ∃ d, (column φ u e.1.1 d, column φ u e.1.2 d) = e.2

variable [DecidableEq B]

def measure (r : ℕ) : Finset (Q × Q) :=
  let g := fast (edges φ u) r
  Finset.univ.filter fun x =>
    ∀ y, (x,y) ∈ g → h y.1 = h y.2

def equal (i j : ℕ) : Bool := decide (measure φ u h i = measure φ u h j)

theorem measure_spec (r : ℕ) (z : Q × Q) :
    z ∈ measure φ u h r ↔ At φ h r z.1 z.2 := by sorry

end

theorem analyse {Q B : Type} [Fintype Q] [DecidableEq Q] [DecidableEq B]
    {k : ℕ} (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B) :
    let n := Fintype.card Q
    let a := PeriodPeel.solve (n.choose 2) (max 1 (n-2) * n.choose 2) (equal φ u h)
    a.1 ≤ max 1 (n-2) * n.choose 2 ∧ 0 < a.2 ∧
    Nat.card (Set.range (At φ h)) = a.1 + a.2 ∧
    ∀ i e : ℕ, 0 < e → (At φ h i = At φ h (i+e) ↔ a.1 ≤ i ∧ a.2 ∣ e) := by sorry

theorem query_bound (M T : ℕ) :
    PeriodPeel.Queries T M.factorial (T + M * (M+1) / 2) (PeriodPeel.solve M T) ∧
    T + M.factorial < 2 ^ (max T (M*M) + 1) := by sorry

theorem at_certificate_iff {Q B : Type} [Fintype Q] {k : ℕ} (φ : Q → List Q)
    (u : ∀ x, (φ x).length = k) (h : Q → B) (s P : ℕ) :
    (0 < P ∧ At φ h s = At φ h (s + P) ∧
      (1 ≤ s → At φ h (s - 1) ≠ At φ h (s - 1 + P)) ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ P → At φ h s ≠ At φ h (s + P / p)) ↔
    (0 < P ∧ ∀ i e : ℕ, 0 < e → (At φ h i = At φ h (i + e) ↔ s ≤ i ∧ P ∣ e)) := by sorry

end NP13
