/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:41:59 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildChainComparison
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint

/-! # The canonical Hochschild comparison for a finite regular envelope -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe u v l
variable (k : Type l) [Field k] {C : Type u} {E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E] [MonoidalLeftAction E C]
  [LinearModuleCategory E C k]

local instance finiteActionAdditive : (actionRight E (𝟙_ C)).Additive := Functor.additive_of_preserves_binary_products _

/-- The internal end of the unit exists by the finite right-adjoint theorem. -/
abbrev finiteEndObject : E := (FiniteRightAdjoint.representable k (actionRight E (𝟙_ C)) (𝟙_ C)).choose

/-- Its representing property, without a semisimplicity or projectivity assumption. -/
def finiteEndInternalHom : ModuleInternalHom E (𝟙_ C) (𝟙_ C) (finiteEndObject k (C := C) (E := E)) :=
  (FiniteRightAdjoint.representable k (actionRight E (𝟙_ C)) (𝟙_ C)).choose_spec.some

variable (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
local notation "h" => finiteEndInternalHom k (C := C) (E := E)

/-- EGNO 7.22.7 for any finite regular enveloping tensor product. A choice of
internal Hom is no longer among the inputs. -/
def finiteTensorComparisonIso (L : TensorBoundaryLaws k C) :
    ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).obj
      (complex (h).endAlgebra k (Bimod.regular (h).endAlgebra)) ≅ tensorComplex k C L :=
  tensorComparisonIso k (h) T r

/-- The tensor-functor complex determined by its own alternating-sum differential. -/
abbrev finiteTensorComplex : CochainComplex (ModuleCat.{max u v} k) ℕ :=
  tensorComplex k C (tensorBoundaryLaws k (h) T r)

/-- The comparison for a finite regular envelope, with all representability and
differential laws supplied internally. -/
def finiteEnvelopingComparisonIso :
    ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).obj
      (complex (h).endAlgebra k (Bimod.regular (h).endAlgebra)) ≅ finiteTensorComplex k T r :=
  finiteTensorComparisonIso k T r _

end CatLib.InternalHochschild
