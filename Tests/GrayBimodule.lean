/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:17:33 +08:00
-/
import CatLib.TwoCategory.Local.Gray.Separable
import CatLib.TwoCategory.Gray.Algebra.Ordered

/-! Checks on the mixed pentagons, adjunction and bimodule section. -/

namespace CatLib.TwoCategory.Gray.Algebra.Tests
open CategoryTheory Bicategory

section
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  {A D X Y : B} (S : Algebra G A) (T : Algebra G D)
  (M : S.Bimodule T X) (N : S.Bimodule T Y)

example : S.regularBimodule.mixed = S.assoc := rfl

example : S.regularBimodule.left = S.regular := rfl

example : S.regularBimodule.right = S.regularRight := rfl

example : M.id.right.hom = 𝟙 X := rfl

example (F : M.Map N) : F.left.hom = F.right.hom := rfl

example : (Bimodule.forget M N).Faithful := inferInstance

example (d : Outer.Coherent S) (m : Outer.Multiplicative S d) :
    (Outer.multiplication S d m).right.hom = S.mul := rfl

example (s : S.Separable) : s.adj.base.counit = s.adj.right.counit.cell := rfl

example (s : S.Separable) : s.sectionOf.cell ≫ s.adj.base.counit = 𝟙 (𝟙 A) :=
  s.sectionOf.split

example (s : S.Separable) : s.toCondensation.f.hom = S.mul := rfl

example [∀ U V : B, Quiver.IsThin (U ⟶ V)] : (unit G).Separable :=
  unitSeparable G

example [∀ U V : B, Quiver.IsThin (U ⟶ V)] {f : A ⟶ G.obj A A}
    (i : 𝟙 (G.obj A A) ≅ S.mul ≫ f) (e : f ≫ S.mul ≅ 𝟙 A) :
    (S.separableOfEquivalence i e).sectionOf.cell = e.inv := rfl

example [Quiver.IsThin B] [∀ U V : B, Quiver.IsThin (U ⟶ V)] :
    S.separableOfThin.dual.right.hom = Pasting.insertR G S.one A := rfl

end

section
variable {P : Type*} [Preorder P] [Monoid P] [MulLeftMono P] [MulRightMono P]

local instance thinTest : Quiver.IsThin (LocallyDiscrete P) := fun _ _ =>
  ⟨fun _ _ => Discrete.ext (Subsingleton.elim _ _)⟩

example {a : P} (i : 1 ≤ a) (m : a * a ≤ a) :
    (Ordered.algebra i m).Separable := (Ordered.algebra i m).separableOfThin

end

#print axioms regularBimodule
#print axioms Bimodule.id
#print axioms Bimodule.mapCategory
#print axioms Bimodule.forget
#print axioms Outer.assocL
#print axioms Outer.assocR
#print axioms Outer.crossing
#print axioms Outer.square
#print axioms Outer.multiplication
#print axioms Bimodule.Adjunction.right
#print axioms Bimodule.Section.right
#print axioms Separable.toCondensation
#print axioms inverseComparison
#print axioms separableOfEquivalence
#print axioms unitSeparable
#print axioms separableOfThin

end CatLib.TwoCategory.Gray.Algebra.Tests
