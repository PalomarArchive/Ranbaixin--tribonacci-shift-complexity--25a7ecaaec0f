module
public import Mathlib.Tactic.Ring

/-! Certifying quartic growth of all coordinates of a sparse transfer system.
The polynomials represent six times the path counts, avoiding rationals. -/

@[expose] public section
namespace MarkerExact
abbrev Row := List (ℕ × ℕ)
abbrev Matrix := List Row

structure Quartic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
deriving DecidableEq, Repr

def value (s : ℤ) (p : Quartic) : ℤ := p.a*s^4+p.b*s^3+p.c*s^2+p.d*s+p.e
def shift (p : Quartic) : Quartic :=
  ⟨p.a,4*p.a+p.b,6*p.a+3*p.b+p.c,4*p.a+3*p.b+2*p.c+p.d,p.a+p.b+p.c+p.d+p.e⟩
def nilPoly : Quartic := ⟨0,0,0,0,0⟩
def addMul (m : ℕ) (p q : Quartic) : Quartic :=
  ⟨m*p.a+q.a,m*p.b+q.b,m*p.c+q.c,m*p.d+q.d,m*p.e+q.e⟩

def applyRow (v : List ℤ) : Row → ℤ
  | [] => 0
  | (j,m)::r => m*v[j]?.getD 0 + applyRow v r
def polyRow (v : List Quartic) : Row → Quartic
  | [] => nilPoly
  | (j,m)::r => addMul m (v[j]?.getD nilPoly) (polyRow v r)

def push (M : Matrix) (v : List ℤ) := M.map (applyRow v)
def run (M : Matrix) (b : List ℤ) : ℕ → List ℤ
  | 0 => b
  | n+1 => push M (run M b n)

lemma value_shift (s : ℤ) (p : Quartic) : value s (shift p) = value (s+1) p := by
  simp only [value,shift]
  ring

lemma map_lookup {α β : Type} (f : α → β) (v : List α) (j : ℕ) (x : α) :
    (v.map f)[j]?.getD (f x) = f (v[j]?.getD x) := by
  rw [List.getElem?_map]
  cases v[j]? <;> rfl

lemma eval_row (s : ℤ) (v : List Quartic) (r : Row) :
    applyRow (v.map (value s)) r = value s (polyRow v r) := by
  induction r with
  | nil => simp [applyRow,polyRow,value,nilPoly]
  | cons h r ih =>
    obtain ⟨j,m⟩ := h
    rw [applyRow,polyRow,ih,show (0 : ℤ) = value s nilPoly by simp [value,nilPoly],map_lookup]
    simp only [value,addMul]
    ring

lemma scale_row (v : List ℤ) (r : Row) :
    applyRow (v.map (6*·)) r = 6 * applyRow v r := by
  induction r with
  | nil => simp [applyRow]
  | cons h r ih =>
    obtain ⟨j,m⟩ := h
    rw [applyRow,applyRow,ih]
    have e := map_lookup (6*·) v j 0
    rw [mul_zero] at e
    rw [e]
    ring

/-- One simultaneous polynomial identity and one starting vector suffice. -/
theorem certificate (M : Matrix) (b : List ℤ) (v : List Quartic) (w : ℕ)
    (step : M.map (polyRow v) = v.map shift)
    (initial : (run M b w).map (6*·) = v.map (value (w+2))) (n : ℕ) :
    (run M b (w+n)).map (6*·) = v.map (value (w+2+n)) := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    have hscale (a : List ℤ) : (push M a).map (6*·) = push M (a.map (6*·)) := by
      simp only [push,List.map_map,Function.comp_def]
      exact congrArg (fun f => M.map f) (funext fun r => (scale_row a r).symm)
    have heval (s : ℤ) : push M (v.map (value s)) = (M.map (polyRow v)).map (value s) := by
      simp only [push,List.map_map,Function.comp_def]
      exact congrArg (fun f => M.map f) (funext (eval_row s v))
    rw [Nat.add_succ,run,hscale,ih,heval,step]
    simp only [List.map_map,Function.comp_def,value_shift,Nat.cast_succ,add_assoc]

def positive (M : Matrix) (b : List ℤ) (s : ℕ) := (run M b (s-2))[0]?.getD 0

theorem initial_coordinate (M : Matrix) (b : List ℤ) (p : Quartic) (v : List Quartic)
    (w : ℕ) (step : M.map (polyRow (p::v)) = (p::v).map shift)
    (initial : (run M b w).map (6*·) = (p::v).map (value (w+2)))
    (s : ℕ) (hs : w+2 ≤ s) :
    6 * positive M b s = value s p := by
  have h := certificate M b (p::v) w step initial (s-(w+2))
  rw [show w + (s - (w+2)) = s-2 by omega,
    show (w : ℤ) + 2 + ↑(s-(w+2)) = (s : ℤ) by omega] at h
  have e := map_lookup (6*·) (run M b (s-2)) 0 0
  rw [mul_zero,h] at e
  exact e.symm

end MarkerExact
