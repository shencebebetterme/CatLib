/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:38:47 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.BraidedInterpolation
public import CatLib.CategoryTheory.Linear.SurvivingIndecomposables
public import CatLib.Models.FiniteGroupRepresentations

/-! # Which indecomposables survive interpolation?

The endomorphism spaces in Deligne's category are finite dimensional.
Fullness and lifting idempotents imply that a surviving indecomposable
maps to a simple representation and that its isomorphism class can be
recovered uniquely from that simple representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits Idempotents
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type} [Field k] {t : k}

instance binarySums : HasBinaryBiproducts (DeligneRep t) :=
  hasBinaryBiproducts_of_finite_biproducts _

instance finiteRows (X Y : Row t) : FiniteDimensional k (X ⟶ Y) := by
  exact inferInstanceAs (FiniteDimensional k (Diagrams k X Y))

instance finiteHom (X Y : DeligneRep t) : FiniteDimensional k (X ⟶ Y) := by
  let : FiniteDimensional k (X.X ⟶ Y.X) :=
    inferInstanceAs (FiniteDimensional k (∀ i j, X.X.X i ⟶ Y.X.X j))
  let L : (X ⟶ Y) →ₗ[k] (X.X ⟶ Y.X) :=
    { toFun := fun f => f.f, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  exact FiniteDimensional.of_injective L (fun _ _ h => Karoubi.hom_ext _ _ h)

instance finiteEnd (X : DeligneRep t) : FiniteDimensional k (End X) :=
  End.linearEquiv.symm.finiteDimensional

variable (k) (n : ℕ) {X Y : DeligneRep (n:k)}

/-- EGNO 9.12.5(iii), the simple-or-zero alternative, independently of
the partition labels. This only needs the Maschke condition. -/
theorem interpolate_simple_or_zero [NeZero (Nat.card (Equiv.Perm (Fin n)) : k)]
    (h : Indecomposable X) :
    Simple ((interpolate k n).obj X) ∨ IsZero ((interpolate k n).obj X) :=
  image_simple_or_zero k (interpolate k n) h (FiniteGroupRepresentations.semisimple k _ _)

/-- Surviving indecomposables cannot become isomorphic under specialization
unless they were already isomorphic. -/
theorem interpolate_injective (h : Indecomposable X) (j : Indecomposable Y)
    (nz : ¬ IsZero ((interpolate k n).obj X))
    (e : (interpolate k n).obj X ≅ (interpolate k n).obj Y) : Nonempty (X ≅ Y) :=
  iso_of_image_iso k (interpolate k n) h j nz e

end CatLib.PartitionDiagram
