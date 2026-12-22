module
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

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

namespace Unanimity
variable {k t : ℕ} (p : Fin (t+1) → ℕ) (hk : 2 ≤ k)
include hk
theorem lcm_lower (hp : ∀ i, 2 ≤ p i) (varied : ∃ i j, p i ≠ p j) :
    let m := (∑ i, p i) + (t+1)
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → Finset.univ.lcm p ≤ n := by sorry

theorem phase_lower (hp : ∀ i, 2 ≤ p i)
    (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (varied : ∃ i j, p i ≠ p j) :
    let m := (∑ i, p i) + (t+1)
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) →
          ((∑ i, (p i - 1) / 2) + 1) * (∏ i, p i) ≤ n := by sorry
end Unanimity

theorem above_landau (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ b ≤ m, ∃ (h : ℕ → Bool) (q : Fin b) (δ : Fin b → Fin k → Fin b) (τ : Fin b → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) →
        m^2 ≤ n ∧
        ∀ (t : ℕ) (a : Fin t → ℕ), (∀ i, 0 < a i) → (∑ i, a i) ≤ m →
          Finset.univ.lcm a + (if 2 ≤ m then 1 else 0) ≤ n := by sorry
end FactorBound
