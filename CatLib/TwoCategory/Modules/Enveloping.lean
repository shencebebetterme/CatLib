/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:09:50 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.Factors
public import CatLib.FusionCategory.ReverseTensor
public import CatLib.TwoCategory.Modules.Generator
public import CatLib.TwoCategory.Modules.Strict
public import CatLib.TwoCategory.Modules.Finiteness
public import CatLib.TwoCategory.StateSum.Pivotal.LoopRestriction

/-! # The free bimodule and its endomorphism category

We use finite semisimple left modules over `E = C ⊠ Cᴹᵒᵖ` as the model for
`C`-`C` bimodule categories. The free bimodule is the regular left `E`-module.
In diagrammatic composition its endomorphism category is tensor equivalent
to `E`. Restricting to `X ⊠ 𝟙` gives the full tensor embedding of `C` needed
for pivotal and spherical descent.

Only the underlying bicategory is used. The assertion for a pivotal
monoidal structure works in any strict Gray presentation biequivalent to it.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory MonoidalCategory MonoidalOpposite DeligneTensorProduct StateSum
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [FusionCategory k C]
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory
local notation "E" => FusionProduct k C Cᴹᵒᵖ

/-- The bicategory of finite semisimple bimodule categories in the
enveloping presentation `Mod(C ⊠ Cᴹᵒᵖ)`. -/
abbrev BimCat := ModCat.{u,u+1} k E

namespace BimCat

/-- The free bimodule on one generator, with the two outer actions. -/
abbrev free : BimCat k C := ModCat.regular k E

/-- Evaluation at the tensor unit recovers an endofunctor of the free
bimodule. The forward functor sends `U` to right tensoring by `U`. -/
abbrev freeEnd : E ≌ EndMonoidal (free k C) := ModCat.regularEnd k E

/-- The identity corresponds to `𝟙 ⊠ 𝟙`, so the free bimodule is simple. -/
theorem simple_free : SimpleObject (free k C) :=
  (ModCat.simple_regular_iff k E).mpr (FusionCategory.simpleUnit k)

/-- The tensor functor sending `X` to right tensoring by `X ⊠ 𝟙`. -/
abbrev freeAction : C ⥤ EndMonoidal (free k C) :=
  leftFactor k C Cᴹᵒᵖ ⋙ (freeEnd k C).functor

/-- On an object `m` of the free bimodule this is `m ⊗ (X ⊠ 𝟙)`. -/
theorem freeAction_obj (X : C) (m : E) :
    ((freeAction k C).obj X).obj.toFunctor.obj m = m ⊗ (leftFactor k C Cᴹᵒᵖ).obj X :=
  rfl

/-- Full faithfulness follows from the Deligne factor inclusion and
the equivalence with module endofunctors. -/
def freeActionFullyFaithful : (freeAction k C).FullyFaithful :=
  (leftFullyFaithful k C Cᴹᵒᵖ).comp (freeEnd k C).fullyFaithfulFunctor

/-- Over a field of characteristic zero, any two simple bimodule categories
are linked by a nonzero bimodule functor. -/
theorem connected [CharZero k] : Connected (BimCat k C) := ModCat.connected k E

/-- There are only finitely many equivalence classes of simple bimodule categories. -/
theorem finiteSimpleObjects [CharZero k] : FiniteSimpleObjects (BimCat k C) :=
  ModCat.finiteSimpleObjects k E

/-- Finite local semisimplicity, adjoints and finite simple decomposition for bimodules. -/
theorem finitePresemisimple [CharZero k] : FinitePresemisimple k (BimCat k C) :=
  ModCat.finitePresemisimple k E

/-- The remaining condition for finite semisimplicity is splitting condensation monads. -/
theorem finiteSemisimple_iff_condensationComplete [CharZero k] :
    FiniteSemisimple k (BimCat k C) ↔ IsCondensationComplete (BimCat k C) :=
  ModCat.finiteSemisimple_iff_condensationComplete k E

/-- A planar pivot on the bimodule bicategory restricts to a pivot on `C`. -/
def pivot {P : Planar (BimCat k C)} (c : Compatible P) : PivotalStructure C := by
  letI := (freeActionFullyFaithful k C).full
  letI := (freeActionFullyFaithful k C).faithful
  exact c.restrict (freeAction k C)

/-- On the bimodule bicategory itself, circularity at the free bimodule
makes the restricted pivot trace-spherical. -/
theorem pivot_trace_spherical [CharZero k] {G : Gray.MonoidStructure (BimCat k C)}
    [SimpleObject G.unit] (lin : Gray.TensorLinear k G) {S : Surface G} (c : S.Circular) :
    (pivot k C S.compatible).IsTraceSpherical := by
  let := simple_free k C
  let := (freeActionFullyFaithful k C).full
  let := (freeActionFullyFaithful k C).faithful
  exact c.restrict_spherical k lin (freeAction k C)

/-- Any choice of pivotal Gray tensor with the circular trace identity on
the bicategory of bimodules forces `C` to admit a spherical structure. -/
theorem spherical [CharZero k] {G : Gray.MonoidStructure (BimCat k C)}
    [SimpleObject G.unit] (lin : Gray.TensorLinear k G) {S : Surface G} (c : S.Circular) :
    AdmitsSphericalStructure C :=
  ⟨_, (pivot_trace_spherical k C lin c).isSpherical⟩

variable {B : Type*} [Bicategory B] (e : Biequivalence (BimCat k C) B)

include e in
/-- A planar pivot in any biequivalent presentation induces a pivot on `C`. -/
theorem pivotal_of_biequivalence {P : Planar B} (c : Compatible P) :
    AdmitsPivotalStructure C := by
  let := (freeActionFullyFaithful k C).full
  let := (freeActionFullyFaithful k C).faithful
  exact c.pivotal_of_biequivalence e (freeAction k C)

include e in
/-- Circularity for each orientation separately suffices to give a spherical
pivot on `C`. This only depends on the linear bicategory of bimodules up to
biequivalence, regardless of the chosen tensor product on `B`. -/
theorem spherical_of_biequivalence [Bicategory.Strict B] {G : Gray.MonoidStructure B}
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [SimpleObject G.unit]
    (lin : Gray.TensorLinear k G) {S : Surface G} (c : S.Circular) :
    AdmitsSphericalStructure C := by
  let := simple_free k C
  let := (freeActionFullyFaithful k C).full
  let := (freeActionFullyFaithful k C).faithful
  exact c.spherical_of_biequivalence k lin e (freeAction k C)

end BimCat
end CatLib.TwoCategory
