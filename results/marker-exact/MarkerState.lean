module
public import Std

@[expose] public section
namespace MarkerExact

structure Track where
  zero : Bool
  carry : Bool
  hit : Bool
  near : Bool
deriving DecidableEq, Repr

structure Node where
  future : Bool
  equal : Bool
  left : Track
  right : Track
deriving DecidableEq, Repr

def track (L a n : Nat) : Track :=
  ⟨decide (a%L=0), decide (L ≤ a%L+n%L), decide ((a+n)%L=0), decide ((a+n)%L+1=L)⟩

def state (L a b n : Nat) : Node :=
  ⟨decide (L ≤ n), decide (a%L=b%L), track L a n, track L b n⟩

def initial : Node := ⟨true,true,⟨true,false,true,true⟩,⟨true,false,true,true⟩⟩

def advance (k d e : Nat) (t : Track) : Track :=
  let h := d+e+t.carry.toNat
  ⟨t.zero && decide (d=0), decide (k ≤ h),
   t.hit && decide (h%k=0), t.near && decide (h%k+1=k)⟩

def stepNode (k u v e : Nat) (f : Bool) (t : Node) : Node :=
  ⟨f, t.equal && decide (u=v), advance k u e t.left, advance k v e t.right⟩

def edge (k : Nat) (t t' : Node) : Prop :=
  ∃ u < k, ∃ v < k, ∃ e < k, ∃ f : Bool,
    t.future = (decide (e≠0) || f) ∧ t' = stepNode k u v e f t

end MarkerExact
