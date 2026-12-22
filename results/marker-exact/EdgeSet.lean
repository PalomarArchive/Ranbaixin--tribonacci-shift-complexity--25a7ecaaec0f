module
public import MarkerState

/-! Finite, executable edge sets. A bit in the union represents a witnessed
edge, with no multiplicity attached to the number of digit choices. -/
@[expose] public section
namespace MarkerExact
namespace Bitmap

def bit (b : Bool) (n : Nat) : Nat := 2*n + b.toNat
def put (t : Track) (n : Nat) := bit t.zero (bit t.carry (bit t.hit (bit t.near n)))
def index (v : Node) := bit v.future (bit v.equal (put v.left (put v.right 0)))

theorem bit_inj {b c : Bool} {m n : Nat} : bit b m = bit c n ↔ b=c ∧ m=n := by
  cases b <;> cases c <;> simp [bit] <;> omega

theorem index_inj {u v : Node} : index u = index v ↔ u=v := by
  obtain ⟨_,_,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩ := u
  obtain ⟨_,_,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩ := v
  simp only [index,put,bit_inj,Node.mk.injEq,Track.mk.injEq,eq_self,and_true,and_assoc]

def fold {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun a n => f a ||| n) 0

theorem test_fold {α : Type} (xs : List α) (f : α → Nat) (j : Nat) :
    (fold xs f).testBit j = true ↔ ∃ x ∈ xs, (f x).testBit j = true := by
  induction xs with
  | nil => simp [fold]
  | cons x xs ih =>
    change Nat.testBit (f x ||| fold xs f) j = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (h|⟨y,hy,t⟩)
      · exact ⟨_,Or.inl rfl,h⟩
      · exact ⟨_,Or.inr hy,t⟩
    · rintro ⟨y,rfl|h,t⟩
      · exact Or.inl t
      · exact Or.inr ⟨_,h,t⟩

def pack (xs : List Node) := fold xs (fun x => 2^index x)

theorem test_pack (xs : List Node) (v : Node) :
    (pack xs).testBit (index v) = true ↔ v ∈ xs := by
  simp [pack,test_fold,Nat.testBit_two_pow,index_inj]

def outgoing (k : Nat) (v : Node) : Nat :=
  fold (List.range k) fun e =>
  fold [false,true] fun f =>
    if v.future = (decide (e≠0) || f) then
      fold (List.range k) fun a =>
      fold (List.range k) fun b =>
        2^index (stepNode k a b e f v)
    else 0

theorem test_outgoing (k : Nat) (v u : Node) :
    (outgoing k v).testBit (index u) = true ↔ edge k v u := by
  unfold outgoing
  simp only [test_fold,List.mem_range]
  have mem (f : Bool) : f ∈ [false,true] := by cases f <;> simp
  simp only [mem,true_and]
  constructor
  · rintro ⟨e,he,f,h⟩
    split at h
    · simp only [test_fold,List.mem_range,Nat.testBit_two_pow,decide_eq_true_eq,index_inj] at h
      obtain ⟨a,ha,b,hb,rfl⟩ := h
      exact ⟨a,ha,b,hb,e,he,f,by assumption,rfl⟩
    · simp at h
  · rintro ⟨a,ha,b,hb,e,he,f,hf,rfl⟩
    refine ⟨e,he,f,?_⟩
    rw [ite_eq_left hf]
    simp only [test_fold,List.mem_range,Nat.testBit_two_pow,decide_eq_true_eq,index_inj]
    exact ⟨a,ha,b,hb,rfl⟩

theorem outgoing_correct {k : Nat} {v : Node} {xs : List Node}
    (h : outgoing k v = pack xs) (u : Node) : edge k v u ↔ u ∈ xs := by
  rw [← test_outgoing,h,test_pack]

end Bitmap
end MarkerExact
