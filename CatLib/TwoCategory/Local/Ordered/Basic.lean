/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:43:18 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Separable
public import CatLib.TwoCategory.Local.Ordered.Maps
public import CatLib.TwoCategory.Local.Gray.Holonomy

/-! # Local modules in an ordered braided Gray monoid

We retain the coherent right module and the entire holonomy of
Décoppet–Xu, Definition 2.1.1 (https://arxiv.org/abs/2307.02843).
A braiding on a partially ordered monoid forces commutativity. In
this case every right module has a unique holonomy, so forgetting
the holonomy is a biequivalence. Both ways of inducing a left action
produce the same interface, as in Lemma 2.1.5.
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

theorem commute_of_braiding (b : Braiding (gray P)) :
    ∀ x y : P, x * y = y * x := (braiding_iff P).mp ⟨b⟩

variable {b : Braiding (gray P)}

/-- No choice of braided structure on a given algebra remains in this model. -/
theorem braided_unique (i j : S.alg.Braided b) : i = j := by
  obtain ⟨n,c,_,_,_⟩ := i
  obtain ⟨m,d,_,_,_⟩ := j
  obtain rfl : c = d := Iso.ext (Subsingleton.elim _ _)
  rfl

/-- The double crossing followed by the action is canonically identified
with the action. All three holonomy diagrams commute by thinness. -/
def RightObject.holonomy (m : S.RightObject) (k : S.alg.Braided b) : m.act.Holonomy k where
  hol := eqToIso (Subsingleton.elim _ _)
  tensor := Iso.ext (Subsingleton.elim _ _)
  action := Iso.ext (Subsingleton.elim _ _)
  unit := Iso.ext (Subsingleton.elim _ _)

theorem RightObject.holonomy_unique (m : S.RightObject) {k : S.alg.Braided b}
    (h h' : m.act.Holonomy k) : h = h' := by
  obtain ⟨i,_,_,_⟩ := h
  obtain ⟨j,_,_,_⟩ := h'
  obtain rfl : i = j := Iso.ext (Subsingleton.elim _ _)
  rfl

/-- A local object has an actual right action and coherent holonomy. -/
structure Local (S : Alg P) (b : Braiding (gray P)) where
  /-- Underlying ordered module. -/
  module : S.RightObject
  /-- The double crossing is trivialized compatibly with product, action and unit. -/
  hol : module.act.Holonomy (S.braided b)

namespace Local

/-- The ambient carrier of a local module. -/
abbrev obj (x : S.Local b) : P := x.module.obj

@[ext] theorem ext {x y : S.Local b} (h : x.obj = y.obj) : x = y := by
  obtain ⟨m,i⟩ := x
  obtain ⟨n,j⟩ := y
  obtain rfl : m = n := RightObject.ext h
  obtain rfl : i = j := m.holonomy_unique i j
  rfl

instance : PartialOrder (S.Local b) := PartialOrder.lift obj fun _ _ => ext

/-- Attach the unique coherent holonomy to a right module. -/
def ofRight (b : Braiding (gray P)) (m : S.RightObject) : S.Local b :=
  ⟨m, m.holonomy (S.braided b)⟩

/-- Form a local module directly from its carrier and fixed-point law. -/
def ofFixed (S : Alg P) (b : Braiding (gray P)) (x : P) (h : x * S.obj = x) : S.Local b :=
  ofRight b ⟨x, S.rightAction h.le⟩

theorem fixedRight (x : S.Local b) : x.obj * S.obj = x.obj := x.module.fixed

theorem fixedLeft (x : S.Local b) : S.obj * x.obj = x.obj :=
  (commute_of_braiding b _ _).trans x.fixedRight

/-- The defining fixed-point condition is also sufficient for locality. -/
theorem exists_iff (S : Alg P) (b : Braiding (gray P)) (x : P) :
    (∃ m : S.Local b, m.obj = x) ↔ x * S.obj = x :=
  ⟨by rintro ⟨m,rfl⟩; exact m.fixedRight, fun h => ⟨ofFixed S b x h,rfl⟩⟩

/-- Forgetting holonomy is an order isomorphism. -/
def forget (S : Alg P) (b : Braiding (gray P)) : S.Local b ≃o S.RightObject where
  toFun := Local.module
  invFun := ofRight b
  left_inv _ := ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Presentation by the fixed points of right multiplication. -/
def fixedPoints (S : Alg P) (b : Braiding (gray P)) : S.Local b ≃o S.Right :=
  (forget S b).trans S.rightOrderIso

/-- The 2-category of local modules forgets to that of right modules
by a biequivalence. -/
def forgetBiequivalence (S : Alg P) (b : Braiding (gray P)) :
    Biequivalence (LocallyDiscrete (S.Local b)) (LocallyDiscrete S.RightObject) :=
  liftEquivalence (forget S b)

/-- The arrows and 2-cells in the local model represent module maps
and module 2-cells. -/
def homEquivalence (m n : S.Local b) :
    (LocallyDiscrete.mk m ⟶ LocallyDiscrete.mk n) ≌ m.module.act.Map n.module.act :=
  let E := forgetBiequivalence S b
  letI := E.isBiequivalence.onHom ⟨m⟩ ⟨n⟩
  (E.functor.mapFunctor ⟨m⟩ ⟨n⟩).asEquivalence.trans
    (RightObject.homEquivalence m.module n.module)

/-- Use a specified exchange of `S` and the module to induce a left action. -/
def induce (m : S.Local b)
    (c : (gray P).obj ⟨S.obj⟩ ⟨m.obj⟩ ⟶ (gray P).obj ⟨m.obj⟩ ⟨S.obj⟩) : Interface S S where
  obj := m.obj
  left := {
    act := c ≫ m.module.act.act
    assoc := eqToIso (Subsingleton.elim _ _)
    left := eqToIso (Subsingleton.elim _ _)
    pentagon := Iso.ext (Subsingleton.elim _ _)
    triangle := Iso.ext (Subsingleton.elim _ _) }
  right := m.module.act
  mixed := eqToIso (Subsingleton.elim _ _)

/-- Induction using the positive crossing. -/
def positive (m : S.Local b) : Interface S S :=
  m.induce (b.braid.atPair _ _)

/-- Induction using the negative crossing. -/
def negative (m : S.Local b) : Interface S S :=
  m.induce (b.crossing.backward.atPair _ _)

theorem positive_eq_negative (m : S.Local b) : m.positive = m.negative := Interface.ext rfl

/-- The bimodule map comparing the induced interfaces lies over the
identity on the original right module. -/
def holonomyMap (m : S.Local b) : Interface.Map m.positive m.negative where
  hom := 𝟙 (LocallyDiscrete.mk m.obj)
  left := eqToIso (Subsingleton.elim _ _)
  right := eqToIso (Subsingleton.elim _ _)

/-- The holonomy and its description by an interface map determine
each other. Both types are contractible in this model. -/
def holonomyEquiv (m : S.Local b) :
    m.module.act.Holonomy (S.braided b) ≃ Interface.Map m.positive m.negative where
  toFun _ := m.holonomyMap
  invFun _ := m.hol
  left_inv _ := m.module.holonomy_unique _ _
  right_inv _ := (Interface.maps m.positive m.negative).symm.injective (Subsingleton.elim _ _)

end Local
end CatLib.TwoCategory.Gray.Ordered.Alg
