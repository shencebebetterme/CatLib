/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:43:43 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteVectorDual
public import CatLib.CategoryTheory.Abelian.DelignePresentation

/-! # Finite vector duals of Deligne products -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
universe l v
variable {k : Type l} [Field k] {C M N : Type*}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [Abelian C] [Linear k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
set_option backward.isDefEq.respectTransparency false

def finiteBilinearValues (k : Type l) [Field k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [Abelian C] [Linear k C] [Abelian M] [Linear k M] :
    ObjectProperty (RightExactBilinearFunctor k C M (ModuleCat.{v} k)) :=
  fun F => ∀ c m, Module.Finite k (F.obj.obj (c,m))

namespace DeligneTensorProduct

variable (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)

/-- Restriction to the exterior pairing, on finite-dimensional values. -/
def finiteRestriction :
    FiniteVectorDual k N ⥤ (finiteBilinearValues k C M).FullSubcategory :=
  (finiteBilinearValues k C M).lift
    ((finiteValues k N).ι ⋙ deligneRestriction k (ModuleCat.{v} k) T.tensor)
    (fun F c m => F.property (T.tensor.obj.obj (c,m)))

attribute [local instance] universal

instance finiteRestriction_equivalence [LocallyFinite k N] :
    T.finiteRestriction.IsEquivalence where
  faithful := by unfold finiteRestriction; infer_instance
  full := by unfold finiteRestriction; infer_instance
  essSurj := by
    constructor
    intro H
    obtain ⟨F,⟨e⟩⟩ := (T.universal (ModuleCat.{v} k)).essSurj.mem_essImage H.obj
    refine ⟨⟨F,?_⟩,⟨ObjectProperty.isoMk _ e⟩⟩
    intro p
    obtain ⟨⟨c,m⟩,f,hf⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) p)
    let : PreservesFiniteColimits F.obj := F.property.1
    let E := ((rightExactBilinear k C M (ModuleCat.{v} k)).ι.mapIso e).app (c,m)
    let : Module.Finite k (H.obj.obj.obj (c,m)) := H.property c m
    exact finiteValues_of_epi F (p := p) (V := H.obj.obj.obj (c,m)) (E.inv ≫ F.obj.map f)

end DeligneTensorProduct
end CatLib
