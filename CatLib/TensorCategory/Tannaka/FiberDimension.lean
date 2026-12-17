/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:46:48 +08:00
-/
module

public import CatLib.TensorCategory.FiberFunctor
public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.Models.FiniteVectorSpaces.Dimension
public import CatLib.Models.FiniteVectorSpaces.Fusion

/-! # Frobenius–Perron dimensions from a fiber functor

An additive tensor functor from a fusion category to finite-dimensional
vector spaces has `dim F(X) = FPdim(X)`. In particular, the existence
of a fiber functor implies integrality.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe w u v
variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [FusionCategory k C] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

/-- Any additive tensor functor with finite-dimensional values realizes the FP character. -/
theorem fusionFPDim_eq_finrank_of_tensorFunctor [F.Additive]
    (fin : ∀ X, FiniteDimensional k (F.obj X)) (X : C) :
    fusionFPDim k X = Module.finrank k (F.obj X) := by
  let K : C ⥤ FGModuleCat k :=
    { obj := fun X => ⟨F.obj X,fin X⟩
      map := fun f => InducedCategory.homMk (F.map f)
      map_id := fun X => InducedCategory.hom_ext (F.map_id X)
      map_comp := fun f g => InducedCategory.hom_ext (F.map_comp f g) }
  let : K.Additive := ⟨fun {_ _ _ _} => InducedCategory.hom_ext F.map_add⟩
  exact (fusionFPDim_map k K
    (fun X Y => InducedCategory.isoMk (Functor.Monoidal.μIso F X Y).symm)
    (InducedCategory.isoMk (Functor.Monoidal.εIso F).symm) X).symm.trans
      (FiniteVectorSpaces.fusionFPDim_eq_finrank k (K.obj X))

/-- A fiber functor forces every `FPdim(X)` to be an integer. -/
theorem integral_of_fiberFunctor (h : IsFiberFunctor k F) : IsIntegralFusion (C := C) k := by
  let := h.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  intro X
  exact ⟨Module.finrank k (F.obj X), by simpa using fusionFPDim_eq_finrank_of_tensorFunctor F h.finite X⟩

end CatLib
