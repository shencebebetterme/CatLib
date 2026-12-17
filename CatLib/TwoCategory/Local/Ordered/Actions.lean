/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:38:19 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Right
public import CatLib.TwoCategory.Local.Gray.Right

/-! # Internal right modules and interfaces

The fixed-point presentation is equivalent to actual right modules
with their action, associator and unitor. For an interface from `S`
to `T` we use a right `S`-action, a left `T`-action and the isomorphism
commuting them. In a locally discrete partial order there is at most
one 2-cell between any two arrows. Thus every compatibility diagram
for the mixed constraint commutes.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}
attribute [local instance] orderedThin

/-- Any action satisfying the carrier inequality admits coherent
associativity and unit constraints. -/
def rightAction (S : Alg P) {x : P} (h : x * S.obj ≤ x) :
    S.alg.RightModule ⟨x⟩ where
  act := ⟨homOfLE h⟩
  assoc := eqToIso (Subsingleton.elim _ _)
  right := eqToIso (Subsingleton.elim _ _)
  pentagon := Iso.ext (Subsingleton.elim _ _)
  triangle := Iso.ext (Subsingleton.elim _ _)

theorem rightAction_iff (S : Alg P) (x : P) :
    Nonempty (S.alg.RightModule ⟨x⟩) ↔ x * S.obj = x :=
  ⟨fun ⟨r⟩ => (right_fixed_iff S x).2 (leOfHom r.act.as), fun h => ⟨S.rightAction h.le⟩⟩

theorem rightAction_unique {x : P} (r t : S.alg.RightModule ⟨x⟩) : r = t := by
  obtain ⟨u, a, i, _, _⟩ := r
  obtain ⟨v, b, j, _, _⟩ := t
  obtain rfl : u = v := Subsingleton.elim _ _
  obtain rfl : a = b := Iso.ext (Subsingleton.elim _ _)
  obtain rfl : i = j := Iso.ext (Subsingleton.elim _ _)
  rfl

theorem leftAction_unique {x : P} (r t : S.alg.LeftModule ⟨x⟩) : r = t := by
  have h : (⟨x,r⟩ : Ordered.Module S.alg) = ⟨x,t⟩ := module_ext rfl
  cases h
  rfl

/-- The ordered 2-category of coherent right modules is obtained by
applying `LocallyDiscrete` to these objects with the order of their carriers. -/
structure RightObject (S : Alg P) where
  /-- Underlying object. -/
  obj : P
  /-- Internal action and its pentagon and triangle. -/
  act : S.alg.RightModule ⟨obj⟩

@[ext] theorem RightObject.ext {m n : S.RightObject} (h : m.obj = n.obj) : m = n := by
  obtain ⟨x, a⟩ := m
  obtain ⟨y, b⟩ := n
  obtain rfl : x = y := h
  rw [rightAction_unique (S := S) a b]

instance : PartialOrder S.RightObject :=
  PartialOrder.lift RightObject.obj fun _ _ => RightObject.ext

theorem RightObject.fixed (m : S.RightObject) : m.obj * S.obj = m.obj :=
  (S.rightAction_iff m.obj).mp ⟨m.act⟩

/-- Forget the uniquely determined right action. -/
def rightOrderIso (S : Alg P) : S.RightObject ≃o S.Right where
  toFun m := ⟨m.obj, m.fixed⟩
  invFun x := ⟨x.val, S.rightAction x.property.le⟩
  left_inv _ := RightObject.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Right modules are precisely interfaces from `S` to the tensor unit. -/
def rightInterface (S : Alg P) :
    Biequivalence (LocallyDiscrete S.RightObject) (LocallyDiscrete (S ⟶ unitAlg P)) :=
  liftEquivalence (S.rightOrderIso.trans S.rightAsBimodule)

/-- The two ways of acting on `(T ⊗ M) ⊗ S`. -/
abbrev Interchange {x : P} (l : T.alg.LeftModule ⟨x⟩) (r : S.alg.RightModule ⟨x⟩) :=
  (gray P).R l.act ⟨S.obj⟩ ≫ r.act ≅
    (gray P).α ⟨T.obj⟩ ⟨x⟩ ⟨S.obj⟩ ≫ (gray P).L ⟨T.obj⟩ r.act ≫ l.act

/-- An interface carries honest commuting actions. Direction agrees
with the convention of the ordered Morita bicategory. -/
structure Interface (S T : Alg P) where
  /-- Underlying object. -/
  obj : P
  /-- Left action. -/
  left : T.alg.LeftModule ⟨obj⟩
  /-- Right action. -/
  right : S.alg.RightModule ⟨obj⟩
  /-- Compatibility of the two actions. -/
  mixed : Interchange (S := S) (T := T) left right

@[ext] theorem Interface.ext {x y : Interface S T} (h : x.obj = y.obj) : x = y := by
  obtain ⟨a,l,r,c⟩ := x
  obtain ⟨b,u,v,d⟩ := y
  obtain rfl : a = b := h
  obtain rfl : l = u := leftAction_unique (S := T) l u
  obtain rfl : r = v := rightAction_unique (S := S) r v
  obtain rfl : c = d := Iso.ext (Subsingleton.elim _ _)
  rfl

instance : PartialOrder (Interface S T) :=
  PartialOrder.lift Interface.obj fun _ _ => Interface.ext

/-- Restrict an interface to its right action. -/
def Interface.toRight (x : Interface S T) : S.RightObject := ⟨x.obj,x.right⟩

/-- Restrict an interface to its left action. -/
def Interface.toLeft (x : Interface S T) : Ordered.Module T.alg := ⟨x.obj,x.left⟩

/-- Comparison with the hom of the existing Morita bicategory. -/
def interfaces (S T : Alg P) : Interface S T ≃o (S ⟶ T) where
  toFun x := ⟨x.obj, fixed x.toLeft, x.toRight.fixed⟩
  invFun x := ⟨x.val, action T.alg x.property.1.le, S.rightAction x.property.2.le,
    eqToIso (Subsingleton.elim _ _)⟩
  left_inv _ := Interface.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Interfaces inherit the ordered Eilenberg–Watts comparison with
equivariant maps of the external module 2-categories. -/
def interfacesWatts (S T : Alg P) :
    Biequivalence (LocallyDiscrete (Interface S T))
      (LocallyDiscrete ((modules S.alg).Maps (modules T.alg))) :=
  liftEquivalence ((interfaces S T).trans (eilenbergWatts S.alg T.alg).symm)

/-- The composite interface is the relative tensor of the two bimodules. -/
def Interface.comp (x : Interface S T) (y : Interface T U) : Interface S U :=
  (interfaces S U).symm (interfaces S T x ≫ interfaces T U y)

theorem Interface.comp_obj (x : Interface S T) (y : Interface T U) :
    (x.comp y).obj = y.obj * x.obj := rfl

theorem Interface.assoc (x : Interface S T) (y : Interface T U) (z : Interface U V) :
    (x.comp y).comp z = x.comp (y.comp z) :=
  Interface.ext (mul_assoc z.obj y.obj x.obj).symm

/-- The diagonal interface is the boundary identity. -/
def diagonalInterface (S : Alg P) : Interface S S := (interfaces S S).symm (𝟙 S)

@[simp] theorem Interface.left_unit (x : Interface S T) : (diagonalInterface S).comp x = x :=
  Interface.ext x.toRight.fixed

@[simp] theorem Interface.right_unit (x : Interface S T) : x.comp (diagonalInterface T) = x :=
  Interface.ext (fixed x.toLeft)

end CatLib.TwoCategory.Gray.Ordered.Alg
