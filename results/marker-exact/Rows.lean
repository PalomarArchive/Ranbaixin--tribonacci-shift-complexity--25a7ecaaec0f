module
public import Blocks
public import Transfer
/-! Row and terminal certificates for counting distinct label sequences. -/
@[expose] public section
namespace MarkerExact.Bitmap

abbrev Ending := List (Block × List Block)

def pull (vs : List Block) (row : Row) := row.map fun ij => vs[ij.1]?.getD []

def rowOK (g : Graph) (vs : List Block) (u : Block) (r : Row) : Prop :=
  valid g 4 u (pull vs r) ∧ r.all (fun ij => decide (ij.1 < vs.length ∧ ij.2=1)) = true

def terminal (g : Graph) (c : Block × List Block) :=
  valid g 1 c.1 c.2 ∧ c.2.all (fun b => !b.isEmpty) = true

def lastOK (g : Graph) (q : ℕ) (u : Block) (n : ℤ) (cs : Ending) : Prop :=
  valid g q u (cs.map Prod.fst) ∧ cs.all (fun c => @decide (terminal g c)
    (by unfold terminal; infer_instance)) = true ∧ n = (cs.map fun c => (c.2.length : ℤ)).sum

instance (g : Graph) (vs : List Block) (u : Block) (r : Row) :
    Decidable (rowOK g vs u r) := by unfold rowOK; infer_instance

instance (g : Graph) (q : ℕ) (u : Block) (n : ℤ) (cs : Ending) :
    Decidable (lastOK g q u n cs) := by unfold lastOK; infer_instance

def RowsOK (g : Graph) (vs : List Block) (m : Matrix) :=
  List.Forall₂ (rowOK g vs) vs m

def TailsOK (g : Graph) (q : ℕ) (vs : List Block) (b : List ℤ) :=
  List.Forall₂ (fun u n => ∃ cs, lastOK g q u n cs) vs b

end MarkerExact.Bitmap
