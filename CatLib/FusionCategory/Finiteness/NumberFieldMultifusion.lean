/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:40:24 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.AlgebraicCoordinates
public import CatLib.CategoryTheory.Semisimple.FrameNumberField

/-!
# A common number field for multifusion categories (EGNO 9.1.8)

The matrix formulation uses simple representatives and fixed simple
decompositions of the unit and the binary tensor products. All associators
and unitors on these representatives, in both directions, have entries
in a single number field. The maps are those of the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Filter Semisimple AlgebraicFrame
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k]

namespace Semisimple.AlgebraicFrame
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] {X Y : C}

/-- Coefficients of an isomorphism and its inverse in two simple frames. -/
def IsoOver (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y)
    (K : IntermediateField ℚ k) (e : X ≅ Y) : Prop :=
  A.DefinedOver B K e.hom ∧ B.DefinedOver A K e.inv

theorem Defined.eventually_iso [IsAlgClosed k] [LocallyFinite k C]
    {A : AlgebraicFrame k X} {B : AlgebraicFrame k Y} {e : X ≅ Y} (h : A.Defined B e.hom) :
    ∀ᶠ S : Finset (algebraicClosure ℚ k) in atTop, A.IsoOver B (fieldOfScalars S) e :=
  h.eventually.and h.inv.eventually

end Semisimple.AlgebraicFrame

namespace AlgebraicTensorCoordinates
variable {C : Type*} [Category* C] [MultifusionCategory k C] (P : AlgebraicTensorCoordinates k C)

/-- All finite matrix data for the unit, the binary products, and the
coherence isomorphisms are defined over the same intermediate field. -/
structure DefinedOver (K : IntermediateField ℚ k) : Prop where
  unit : P.unit.DefinedOver P.unit K (𝟙 _)
  binary (i j : SimpleClass C) : (P.binary i j).DefinedOver (P.binary i j) K (𝟙 _)
  assoc (i j l : SimpleClass C) :
    (((simple k i).tensor P.binary (simple k j)).tensor P.binary (simple k l)).IsoOver
      ((simple k i).tensor P.binary ((simple k j).tensor P.binary (simple k l)))
      K (α_ i.rep j.rep l.rep)
  left (i : SimpleClass C) : (P.unit.tensor P.binary (simple k i)).IsoOver
    (simple k i) K (λ_ i.rep)
  right (i : SimpleClass C) : ((simple k i).tensor P.binary P.unit).IsoOver
    (simple k i) K (ρ_ i.rep)

/-- These coordinates descend simultaneously and permit enlarging the
field by finitely many more algebraic scalars. -/
theorem eventually_definedOver [IsAlgClosed k] :
    ∀ᶠ S : Finset (algebraicClosure ℚ k) in atTop, P.DefinedOver (fieldOfScalars S) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  have m (i j : SimpleClass C) := (P.binary i j).defined_id.eventually
  have a (i j l : SimpleClass C) :=
    (P.assoc (simple k i) (simple k j) (simple k l)).eventually_iso
  have u (i : SimpleClass C) := (P.left (simple k i)).eventually_iso
  have v (i : SimpleClass C) := (P.right (simple k i)).eventually_iso
  filter_upwards [P.unit.defined_id.eventually, eventually_all.mpr fun i => eventually_all.mpr (m i),
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (a i j),
    eventually_all.mpr u, eventually_all.mpr v] with S h m a u v
  exact ⟨h,m,a,u,v⟩

end AlgebraicTensorCoordinates

universe u
/-- The multifusion category assertion of EGNO Corollary 9.1.8 in simple
matrix coordinates. No connectedness or simple unit hypothesis is needed. -/
theorem MultifusionCategory.exists_numberField_coordinates
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (C : Type (u+1))
    [Category.{u} C] [MultifusionCategory k C] :
    ∃ K : IntermediateField ℚ k, NumberField K ∧
      ∃ P : AlgebraicTensorCoordinates k C, P.DefinedOver K := by
  obtain ⟨P⟩ := exists_algebraic_coordinates k C
  obtain ⟨S,h⟩ := P.eventually_definedOver.exists
  exact ⟨_,numberField_fieldOfScalars S,P,h⟩

end CatLib
