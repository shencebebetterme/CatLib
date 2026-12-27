/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:19:14 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentCriterion
public import CatLib.FusionCategory.Grading.ProductMarked
public import CatLib.FusionCategory.Grading.MarkedBimodule

/-!
# The balanced equivalence criterion for fixed-base extensions

Equivalence over B is equivalent to a family of bimodule equivalences
on the original pieces, with balanced outer-linear comparisons for every
pairing, satisfying the tetrahedral square for every triple. In particular
the function from the grading group to the Brauer–Picard group is an
invariant of marked equivalence.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§6 and 8, and quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading.FixedExtension
open CategoryTheory PicardMultiplication
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    (X Y : FixedExtension k G B)

/-- A marked equivalence is precisely a balanced comparison of the
original products that identifies the two associators. -/
theorem equivalent_iff_productIso :
    X.Equivalent Y ↔ ∃ j : X.2.products.ProductIso Y.2.products,
      j.Intertwines X.2.associator.val Y.2.associator.val := by
  constructor
  · intro h
    obtain ⟨j,hj,w,r⟩ := (X.equivalent_iff_componentwise Y).mp h
    obtain ⟨e,he⟩ := MonoidallyIsomorphic.symm r
    let p : MarkedMap X.2.associator Y.2.associator := { j := j, equiv := hj, w := w, e := e, monoidal := he }
    exact ⟨p.productIso,p.intertwines⟩
  · rintro ⟨j,w⟩
    exact X.equivalent_of_productIso Y j w

theorem realize_eq_iff_productIso [Finite G] :
    X.realize.classOf = Y.realize.classOf ↔ ∃ j : X.2.products.ProductIso Y.2.products,
      j.Intertwines X.2.associator.val Y.2.associator.val :=
  (X.realize_eq_iff Y).trans (X.equivalent_iff_productIso Y)

/-- The inverse grades give witnesses of invertibility. The actual
bimodule functors give pointwise equality of the classes. -/
theorem classFunction_eq (h : X.Equivalent Y) : X.1 = Y.1 := by
  obtain ⟨j,_⟩ := (X.equivalent_iff_productIso Y).mp h
  rw [← X.2.represents,← Y.2.represents]
  funext g
  exact (InvertibleBimoduleClass.of_eq_iff _ _).mpr ⟨j.J g⟩

end CatLib.FusionGrading.FixedExtension
