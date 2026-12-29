/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:26:29 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Coordinates

/-! # The low-order metric tables and their changes of basis

At cyclic order five the generator can be replaced by its square. For
the Klein group the six permutations act on the three nonzero elements.
The same change must act on both the quadratic form and the sign character.
-/

@[expose] public section
noncomputable section

namespace CatLib.LowRankPointed.Shape

/-- The two coordinates of a cyclic group use the unit as a dummy second generator. -/
def basis : (s : Shape) → s.G × s.G
  | cyclicTwo => (Cyclic.gen 2, 1)
  | cyclicThree => (Cyclic.gen 3, 1)
  | cyclicFour => (Cyclic.gen 4, 1)
  | kleinFour => (Klein.x, Klein.y)
  | cyclicFive => (Cyclic.gen 5, 1)

def exponents : (s : Shape) → s.G → ℕ × ℕ
  | cyclicTwo => fun g => (g.toAdd.val, 0)
  | cyclicThree => fun g => (g.toAdd.val, 0)
  | cyclicFour => fun g => (g.toAdd.val, 0)
  | kleinFour => fun g => (g.toAdd.1.val, g.toAdd.2.val)
  | cyclicFive => fun g => (g.toAdd.val, 0)

def expand (s : Shape) (a : s.G × s.G) (g : s.G) : s.G :=
  a.1 ^ (s.exponents g).1 * a.2 ^ (s.exponents g).2

theorem expand_basis (s : Shape) : ∀ g, s.expand s.basis g = g := by
  cases s <;> decide +kernel

def autOrder : Shape → ℕ
  | cyclicTwo => 1
  | cyclicThree | cyclicFour => 2
  | kleinFour => 6
  | cyclicFive => 4

/-- The complete list of possible images of the generators. -/
def images : (s : Shape) → Fin s.autOrder → s.G × s.G
  | cyclicTwo => fun _ => (Cyclic.gen 2, 1)
  | cyclicThree => fun i => (Cyclic.gen 3 ^ (i.val+1), 1)
  | cyclicFour => fun i => (Cyclic.gen 4 ^ (2*i.val+1), 1)
  | kleinFour => fun i =>
    match i.val with
    | 0 => (Klein.x, Klein.y)
    | 1 => (Klein.x, Klein.z)
    | 2 => (Klein.y, Klein.x)
    | 3 => (Klein.y, Klein.z)
    | 4 => (Klein.z, Klein.x)
    | _ => (Klein.z, Klein.y)
  | cyclicFive => fun i => (Cyclic.gen 5 ^ (i.val+1), 1)

def move (s : Shape) (i : Fin s.autOrder) : s.G → s.G := s.expand (s.images i)

theorem move_properties (s : Shape) : ∀ i : Fin s.autOrder,
    (∀ x y, s.move i (x*y) = s.move i x * s.move i y) ∧
    (∀ x y, s.move i x = s.move i y → x = y) := by
  cases s <;> decide +kernel

def aut (s : Shape) (i : Fin s.autOrder) : s.G ≃* s.G :=
  MulEquiv.ofBijective (MonoidHom.mk' (s.move i) (s.move_properties i).1)
    (Finite.injective_iff_bijective.mp (fun _ _ => (s.move_properties i).2 _ _))

private theorem move_complete (s : Shape) : ∀ a : s.G × s.G,
    (∀ x y, s.expand a x = s.expand a y → x = y) →
    ∃ i, ∀ x, s.expand a x = s.move i x := by
  cases s <;> decide +kernel

theorem aut_complete {s : Shape} (e : s.G ≃* s.G) : ∃ i, e = s.aut i := by
  let a := (e s.basis.1, e s.basis.2)
  have ha (x : s.G) : s.expand a x = e x := by
    change e _ ^ _ * e _ ^ _ = e x
    rw [← map_pow, ← map_pow, ← map_mul]
    exact congrArg e (s.expand_basis x)
  obtain ⟨i,hi⟩ := s.move_complete a (fun x y h =>
    e.injective ((ha x).symm.trans (h.trans (ha y))))
  exact ⟨i, MulEquiv.ext fun x => (ha x).symm.trans (hi x)⟩

/-- Numbers of proposed quadratic forms in each shape. -/
def formCount : Shape → ℕ
  | cyclicFour => 4
  | kleinFour => 5
  | _ => 2

instance (s : Shape) : NeZero s.formCount := by
  constructor
  cases s <;> decide

/-- The number of sign orbits depends on the isometry group of the form. -/
def signCount (s : Shape) (i : Fin s.formCount) : ℕ :=
  match s with
  | cyclicTwo | cyclicFour => 2
  | cyclicThree | cyclicFive => 1
  | kleinFour => match i.val with
    | 1 => 2
    | 3 => 4
    | _ => 3

instance (s : Shape) (i : Fin s.formCount) : NeZero (s.signCount i) := by
  constructor
  revert i
  cases s <;> decide +kernel

/-- In the Klein case the three columns are the values of the quadratic form
in fourth-root exponents. The rows are toric code, three fermions, two positive
semions, opposite semions, and two negative semions. -/
def kleinRow (i j : ℕ) : Klein.Coordinates :=
  let u : ZMod 2 := if j < 2 then 0 else 1
  let v : ZMod 2 := if j = 0 then 0 else 1
  match i with
  | 0 => (0,0,2,u,v)
  | 1 => (2,2,2,u,v)
  | 2 => (1,1,2,u,v)
  | 3 => (1,3,0,u,j)
  | _ => (3,3,2,u,v)

/-- Cyclic exponents are relative to the root of order twice the rank. -/
def row : (s : Shape) → ℕ → ℕ → s.Coordinates
  | cyclicTwo => fun i j => (2*i+1, j)
  | cyclicThree => fun i _ => (2*i+2, 0)
  | cyclicFour => fun i j => (2*i+1, j)
  | kleinFour => kleinRow
  | cyclicFive => fun i _ => (2*i+2, 0)

abbrev Index (s : Shape) := Σ i : Fin s.formCount, Fin (s.signCount i)

def representative (s : Shape) (a : s.Index) : Table s.G s.modulus :=
  s.table (s.row a.1.val a.2.val)

theorem representative_valid (s : Shape) : ∀ a, (s.representative a).Valid := by
  cases s <;> decide +kernel

theorem sign_zero (s : Shape) : ∀ i g, (s.representative ⟨i,0⟩).sign g = 0 := by
  cases s <;> decide +kernel

theorem q_independent (s : Shape) : ∀ a g, (s.representative a).q g =
    (s.representative ⟨a.1,0⟩).q g := by
  cases s <;> decide +kernel

/-- Every metric table reduces to a displayed row by a change of basis. -/
theorem representative_complete (s : Shape) : ∀ c, (s.table c).Valid →
    ∃ a i, (s.representative a).Agrees (s.table c) (s.move i) := by
  cases s <;> decide +kernel

/-- Distinct rows, including the sign index, are inequivalent. -/
theorem representative_unique (s : Shape) : ∀ a b i,
    (s.representative a).Agrees (s.representative b) (s.move i) → a = b := by
  cases s <;> decide +kernel

end CatLib.LowRankPointed.Shape
