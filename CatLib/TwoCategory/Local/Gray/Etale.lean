/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:18:15 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Separable
public import CatLib.TwoCategory.Local.Gray.Adjunction
public import CatLib.TwoCategory.Local.Gray.Thin

/-! # Braided separable algebras and local splittings

A bimodule section of the multiplication counit induces a section
in the local 2-category whenever the multiplication map is local.
The return map is automatically local by mates. In locally thin
sylleptic examples the holonomies and compatibility are automatic.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Algebra
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {A : B} {S : Algebra G A} {b : Braiding G}

namespace LocalModule
variable {k : S.Braided b} {M N : LocalModule k}

/-- A separable right-module adjunction with local forward map lifts
together with its specified splitting. -/
def liftSeparable (F : M ⟶ N) {H : N.base ⟶ M.base}
    (a : SeparableAdjunction F.obj H) :
    Σ K : N ⟶ M, SeparableAdjunction F K :=
  let d := liftRight F a.toAdjunction
  ⟨d.1, d.2, ObjectProperty.homMk a.section_, ObjectProperty.hom_ext _ a.section_counit⟩

end LocalModule

/-- An étale algebra has a braiding and a bimodule splitting for the
counit of multiplication. Connectedness is a separate property. -/
structure Etale (S : Algebra G A) (b : Braiding G) extends S.Separable where
  braided : S.Braided b

namespace Etale
variable (d : S.Etale b)

/-- The standard outer and regular modules of the same algebra. -/
abbrev square := (Outer.square S d.coherent).underlying

abbrev multiplication : d.square ⟶ S.regularBimodule.underlying :=
  (Outer.multiplication S d.coherent d.multiplicative).right

/-- When multiplication preserves the chosen holonomies, its bimodule
section gives a 2-condensation within local modules. -/
def condense (p : d.square.action.Holonomy d.braided)
    (q : S.regularRight.Holonomy d.braided) (h : p.Compatible q d.multiplication) :
    Condensation (⟨d.square,p⟩ : LocalModule d.braided)
      (⟨S.regularBimodule.underlying,q⟩ : LocalModule d.braided) :=
  (LocalModule.liftSeparable (M := ⟨d.square,p⟩) (N := ⟨S.regularBimodule.underlying,q⟩)
    ⟨d.multiplication,h⟩ d.sectionOf.right).2.toCondensation

variable [∀ X Y : B, Quiver.IsThin (X ⟶ Y)]

/-- Specialization with canonical holonomies from a syllepsis. -/
def sylleptic (s : Syllepsis b) :
    Condensation (⟨d.square,d.square.action.localOfSyllepsis d.braided s⟩ : LocalModule d.braided)
      (⟨S.regularBimodule.underlying,d.braided.regular⟩ : LocalModule d.braided) :=
  d.condense _ _ (RightModule.Holonomy.compatible_of_thin _ _ _)

/-- All braided algebras in the ordered models carry étale data. -/
def ofThin [Quiver.IsThin B] (k : S.Braided b) : S.Etale b :=
  ⟨separableOfThin S, k⟩

end Etale
end CatLib.TwoCategory.Gray.Algebra
