/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:40:26 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductRepresentatives
public import CatLib.FusionCategory.Grading.ProductObstruction
public import CatLib.FusionCategory.Grading.ProductAssociators

/-!
# The two successive obstruction tests for extensions

Start with a normalized multiplicative family `c g` of invertible
bimodule classes. Choose representatives and arbitrary universal products
`P` on them. The first obstruction tests nonemptiness of the space of
associative product classes. In this space test `O₄(x) = 0`. The zero
locus is nonempty exactly when the original family admits an extension.
The representatives used in the two tests may be chosen in advance.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Theorem 1.3 and §8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory PicardMultiplication
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {c : G → InvertibleBimoduleClass.{u+1,u} k B B}
    (P : PicardMultiplication k G B)

/-- The third obstruction detects whether there is a point on which to
evaluate the fourth. The initial pairings of `P` need not be associative. -/
theorem PicardMultiplication.obstruction₃_eq_zero_iff_classes :
    P.obstruction₃ = 0 ↔ Nonempty (AssociativeProducts.Classes P) := by
  rw [P.obstruction₃_eq_zero_iff_associativeProducts]
  exact ⟨fun ⟨m⟩ => ⟨m.classOf⟩, fun ⟨x⟩ => ⟨x.out⟩⟩

namespace InvertibleBimoduleClass
variable (e : P.classOf = c)

include e in
/-- Every extension can be tested on any given representatives of `c`.
In particular the zero locus criterion is independent of all preliminary
choices of bimodules and products. -/
theorem Extension.nonempty_iff_zero_locus :
    Nonempty (Extension c) ↔
      ∃ x : AssociativeProducts.Classes P, AssociativeProducts.obstruction₄ x = 0 := by
  constructor
  · intro h
    obtain ⟨Q,f,w,v⟩ := Extension.nonempty_iff.mp h
    obtain ⟨m,⟨j⟩⟩ := P.exists_productIso Q (e.trans f.symm)
    let n : P.AssociativeProducts := ⟨m,j.hasReassociation w⟩
    exact ⟨n.classOf,(j.obstruction₄_congr _ w).trans v⟩
  · rintro ⟨x,v⟩
    exact ⟨e ▸ AssociativeProducts.extension x v⟩

namespace IsMultiplicative
variable (t : IsMultiplicative c) (h₁ : c 1 = regular k B)

/-- A common domain for both tests. Any other presentation gives the
same existence criterion by `Extension.nonempty_iff_zero_locus`. -/
def presentation := (t.exists_picardMultiplication h₁).choose

omit [IsAlgClosed k] [CharZero k] in
theorem presentation_classOf : (t.presentation h₁).classOf = c :=
  (t.exists_picardMultiplication h₁).choose_spec

/-- On the first step the class in `H³(G,Inv(Z(B)))` tests whether
the `H²` torsor of product choices is inhabited. -/
theorem obstruction₃_eq_zero_iff_classes :
    t.onLift.obstruction₃ = 0 ↔ Nonempty (AssociativeProducts.Classes (t.presentation h₁)) :=
  (t.obstruction₃_eq_zero_iff_presentation _ (t.presentation_classOf h₁)).trans
    (t.presentation h₁).obstruction₃_eq_zero_iff_classes

/-- On the second step the original class family admits a coherent system
exactly when some product class has zero obstruction in `H⁴(G,kˣ)`. -/
theorem extension_iff :
    Nonempty (Extension c) ↔ ∃ x : AssociativeProducts.Classes (t.presentation h₁),
      AssociativeProducts.obstruction₄ x = 0 :=
  Extension.nonempty_iff_zero_locus _ (t.presentation_classOf h₁)

/-- A zero of `O₄` yields extension data on the original classes. For
finite `G` the underlying graded fusion category is `X.system.Total`. -/
def extension (x : AssociativeProducts.Classes (t.presentation h₁))
    (v : AssociativeProducts.obstruction₄ x = 0) : Extension c where
  products := (t.presentation h₁).withProducts x.out.val
  represents := t.presentation_classOf h₁
  associator := AssociativeProducts.associator x v

end IsMultiplicative
end InvertibleBimoduleClass
end CatLib
