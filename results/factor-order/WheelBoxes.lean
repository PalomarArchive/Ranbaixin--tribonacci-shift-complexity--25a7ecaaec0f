module
public import WheelProbe

@[expose] public section
namespace FactorBound.Unanimity

variable {t : ℕ} (p : Fin t → ℕ)
abbrev Phases := ∀ i, ZMod (p i)

/-- The product need not be named when applying CRT inductively. -/
lemma common_multiple (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (i : Fin t) (s : Finset (Fin t)) (hi : i ∉ s) :
    ∃ d, (p i).Coprime d ∧ ∀ j ∈ s, p j ∣ d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.coprime_one_right _, by simp⟩
  | @insert j s _ ih =>
    simp only [Finset.mem_insert, not_or] at hi
    obtain ⟨d,cd,hs⟩ := ih hi.2
    refine ⟨p j*d, (cop i j hi.1).mul_right cd, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with e | h
    · subst k; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (hs k h) _

lemma crt (hp : ∀ i, 2 ≤ p i) (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (target : Phases p) : ∃ r : ℕ, ∀ i, (r : ZMod (p i)) = target i := by
  have : ∀ i, NeZero (p i) := fun i => ⟨by have := hp i; omega⟩
  have aux (s : Finset (Fin t)) : ∃ r : ℕ, ∀ i ∈ s, (r : ZMod (p i)) = target i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨d,cd,hs⟩ := common_multiple p cop i s hi
      obtain ⟨y,hy,hz⟩ := Nat.chineseRemainder cd (target i).val x
      refine ⟨y, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with e | h
      · subst j
        exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hy).trans (ZMod.natCast_zmod_val _)
      · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hz.of_dvd (hs j h))).trans (hx j h)
  simpa using aux Finset.univ


/-- Choose one coordinate and a strictly positive shift smaller than half a turn. -/
abbrev Tag := Σ i : Fin t, Fin ((p i-1)/2)

def amount (a : Tag p) (i : Fin t) : ℕ := if i = a.1 then a.2.val+1 else 0

lemma small (hp : ∀ i, 2 ≤ p i) (a : Tag p) (i) : 2 * amount p a i < p i := by
  unfold amount
  split
  · subst i; have := a.2.isLt; omega
  · have := hp i; omega

lemma cast_ne {m d : ℕ} (hd : 0 < d) (hm : d < m) : (d : ZMod m) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => (not_le.mpr hm) (Nat.le_of_dvd hd h)

def permit (a : Tag p) (i : Fin t) (x : ZMod (p i)) : Prop :=
  x ≠ 0 ∧ x + ↑(amount p a i) ≠ 0

def box (a : Tag p) (x : Phases p) : Prop := ∀ i, permit p a i (x i)

lemma unit_box (hp : ∀ i, 2 ≤ p i) (a : Tag p) : box p a (fun _ => 1) := by
  intro i
  have := small p hp a i
  have := hp i
  refine ⟨by simpa using cast_ne (d:=1) (m:=p i) (by decide) (by omega),?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using
    cast_ne (m:=p i) (d:=1+amount p a i) (by omega) (by omega)

lemma project (hp : ∀ i, 2 ≤ p i) {a b : Tag p} {x y : Phases p}
    (incl : ∀ z : Phases p, box p a (x+z) → box p b (y+z))
    (i : Fin t) (r : ZMod (p i)) (good : permit p a i (x i+r)) :
    permit p b i (y i+r) := by
  let z : Phases p := Function.update (fun j => 1-x j) i r
  have sub : box p a (x+z) := by
    intro j
    by_cases e : j = i
    · subst j; simpa [z] using good
    · simpa [z,e] using unit_box p hp a j
  simpa [z] using incl z sub i

lemma two_holes {m c d : ℕ} (hc : 2*c < m) (hd : 2*d < m) (x y : ZMod m)
    (eq : ∀ z, (x+z ≠ 0 ∧ x+z+↑c ≠ 0) ↔ (y+z ≠ 0 ∧ y+z+↑d ≠ 0)) :
    x=y ∧ c=d := by
  have same (z : ZMod m) : (x=z ∨ x+↑c=z) ↔ (y=z ∨ y+↑d=z) := by
    have e := not_congr (eq (-z))
    rw [add_right_comm x,add_right_comm y] at e
    simpa only [←sub_eq_add_neg,sub_ne_zero,←not_or,not_not] using e
  have xy : x = y := by
    by_contra ne
    have u := ((same x).mp (.inl rfl)).resolve_left (Ne.symm ne)
    have v := ((same y).mpr (.inl rfl)).resolve_left ne
    have both : (↑(c+d) : ZMod m) = 0 := by
      apply add_left_cancel (a := x)
      rw [Nat.cast_add, ← add_assoc,v,u,add_zero]
    have h := (ZMod.natCast_eq_zero_iff _ _).mp both
    have zero : c+d=0 := by
      by_contra! z
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero z) h
      omega
    rw [show c=0 by omega, Nat.cast_zero,add_zero] at v
    contradiction
  subst y
  have eqc : x+↑c=x+↑d := by
    rcases (same (x+↑c)).mp (.inr rfl) with h|h
    · rcases (same (x+↑d)).mpr (.inr rfl) with v|v
      · exact h.symm.trans v
      · exact v
    · exact h.symm
  exact ⟨rfl,((ZMod.natCast_eq_natCast_iff _ _ _).mp (add_left_cancel eqc)).eq_of_lt_of_lt
    (by omega) (by omega)⟩

theorem box_injective (hp : ∀ i, 2 ≤ p i) {a b : Tag p} {x y : Phases p}
    (eq : ∀ z : Phases p, box p a (x+z) ↔ box p b (y+z)) : a=b ∧ x=y := by
  have h (i) : x i = y i ∧ amount p a i = amount p b i :=
    two_holes (small p hp a i) (small p hp b i) _ _ fun z =>
      ⟨project p hp (fun u => (eq u).mp) i z,project p hp (fun u => (eq u).mpr) i z⟩
  refine ⟨?_,funext (fun i => (h i).1)⟩
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  have d := (h i).2
  by_cases e : i = j
  · subst j
    simp [amount] at d
    rw [Fin.ext d]
  · simp [amount,e] at d

end FactorBound.Unanimity
