module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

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


/-- General upper bound for the synchronized, most-significant-digit-first
    factor equality predicate in any base, with a total output machine. -/
theorem factor_upper {k m : ℕ} (hk : 2 ≤ k) {A : Type}
    (h : ℕ → A) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → A)
    (H : Generates h q δ τ) :
    let n := m^4 * (2*m)^(8*m)
    ∃ (start : Fin n) (step : Fin n → Col k → Fin n) (out : Fin n → Bool),
      ∀ w : List (Col k), out (w.foldl step start) = true ↔ equalAt h (w.foldl extend initial) := by
  sorry
end FactorBound
