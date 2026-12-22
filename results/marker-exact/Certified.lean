module
public import EdgeSet
@[expose] public section
namespace MarkerExact.Bitmap

abbrev Graph := List (Node × Nat)
def Correct (k : Nat) (g : Graph) := ∀ c ∈ g, outgoing k c.1 = c.2

theorem cons_ok {k : Nat} {v : Node} {mask : Nat} {g : Graph}
    (h : outgoing k v = mask) (t : Correct k g) : Correct k ((v,mask)::g) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|m
  · exact h
  exact t _ m

theorem nil_ok {k : Nat} : Correct k [] := by simp [Correct]

end MarkerExact.Bitmap
