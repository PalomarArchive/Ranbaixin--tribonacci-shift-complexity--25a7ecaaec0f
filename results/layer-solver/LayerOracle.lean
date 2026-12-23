module
public import PairTable

@[expose] public section
namespace NP13
open LayerCount Table
variable {Q B : Type} {k : ℕ}
variable (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B)

def column (x : Q) (d : Fin k) : Q :=
  (φ x).get (Fin.cast (u x).symm d)

theorem literal : At φ h = Layer (column φ u) h := by
  have row (l : List Q) (hl : l.length = k) :
      List.ofFn (fun d => l.get (Fin.cast hl.symm d)) = l := by
    subst k
    exact List.ofFn_get l
  have step : morphism (column φ u) = List.flatMap φ := by
    have hf (x : Q) : List.ofFn (column φ u x) = φ x := row _ (u x)
    funext w
    simp only [morphism, hf]
  funext r x y
  simp only [At,Layer,block_direct,step]

variable [Fintype Q] [DecidableEq Q]

def edges : T (Q × Q) :=
  Finset.univ.filter fun e => ∃ d, (column φ u e.1.1 d, column φ u e.1.2 d) = e.2

def same (z : Q × Q) := h z.1 = h z.2

theorem eval_layer (r : ℕ) (z : Q × Q) :
    Table.test (fast (edges φ u) r) (same h) z ↔ At φ h r z.1 z.2 := by
  rw [literal φ u h, fast_ok]
  induction r generalizing z with
  | zero => simp [Layer,block,same]
  | succ r ih =>
    rw [Function.iterate_succ_apply',layer_step]
    simp only [Table.test, edges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro t d
      exact (ih (_, _)).mp (t _ ⟨d,rfl⟩)
    · rintro t y ⟨d,rfl⟩
      exact (ih _).mpr (t d)

variable [DecidableEq B]

def measure (r : ℕ) : Finset (Q × Q) :=
  let g := fast (edges φ u) r
  Finset.univ.filter fun x =>
    ∀ y, (x,y) ∈ g → h y.1 = h y.2

theorem measure_spec (r : ℕ) (z : Q × Q) :
    z ∈ measure φ u h r ↔ At φ h r z.1 z.2 := by
  simp only [measure,Finset.mem_filter,Finset.mem_univ,true_and]
  exact eval_layer φ u h r z

def equal (i j : ℕ) : Bool := decide (measure φ u h i = measure φ u h j)

theorem equal_ok (i j : ℕ) :
    equal φ u h i j = true ↔ At φ h i = At φ h j := by
  rw [equal, decide_eq_true_eq]
  constructor
  · intro e
    funext x y
    exact propext ((measure_spec φ u h i (x,y)).symm.trans
      (e.symm ▸ measure_spec φ u h j (x,y)))
  · intro e
    apply Finset.ext
    intro z
    rw [measure_spec, measure_spec, e]

end NP13
