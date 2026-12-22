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

lemma represent (hk : 2 ≤ k) (n : ℕ) : ∃ w : List (Fin k), w.foldl appendDigit 0 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n=0
    · exact ⟨[],z.symm⟩
    obtain ⟨w,e⟩ := ih (n/k) (Nat.div_lt_self (by omega) hk)
    refine ⟨w ++ [⟨n%k,Nat.mod_lt _ (by omega)⟩],?_⟩
    rw [List.foldl_append,e]
    exact Nat.div_add_mod' n k

/-- Collapse states with identical continuations so that zero padding does not require
    an extra state. We do not assume a literal zero loop in the input machine. -/
theorem normalize (hk : 2 ≤ k) {h : ℕ → A} {q : Fin m} {δ : Fin m → Fin k → Fin m} {τ : Fin m → A}
    (H : Generates h q δ τ) :
    ∃ (g : ℕ → Fin m) (d : Fin m → Fin k → Fin m),
      (∀ i z, g (i*k+z.val) = d (g i) z) ∧ (∀ i, h i = τ (g i)) := by
  classical
  let view := fun (s : Fin m) (w : List (Fin k)) => τ (w.foldl δ s)
  let res := fun (n : ℕ) (w : List (Fin k)) => h (w.foldl appendDigit n)
  let pick := fun f => if e : ∃ u, view u = f then Classical.choose e else q
  let g := fun i => pick (res i)
  have t (i : ℕ) : view (g i) = res i := by
    have ex : ∃ u, view u = res i := by
      obtain ⟨w,rfl⟩:=represent hk i
      refine ⟨w.foldl δ q,?_⟩
      funext u
      simpa only [List.foldl_append] using H (w++u)
    unfold g pick
    rw [dite_eq_left ex]
    exact Classical.choose_spec ex
  refine ⟨g,fun s b => pick (view (δ s b)),?_,fun i => (congrFun (t i) []).symm⟩
  intro i z
  apply congrArg pick
  funext w
  exact (congrFun (t i) (z::w)).symm

end FactorBound

