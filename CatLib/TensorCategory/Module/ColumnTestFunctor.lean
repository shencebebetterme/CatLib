/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:49:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.ColumnFunctorsSemisimple

/-! # Detecting nonzero module functors with a column

An additive module functor which is nonzero at m is nonzero on some
translate of m by a simple unit summand. These translates are the values
of module functors out of the corresponding columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [MultifusionCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

/-- Restrict the orbit functor to objects in a column. -/
def columnOrbit {U : C} (u : Retract U (𝟙_ C)) (m : M) :
    RightExactModuleFunctor C (Column u) M k := by
  let := regularLinearModuleCategory k (C := C)
  let j := fullSubcategoryModuleInclusion (column u) (columnClosed u)
  let o := actionRightModuleFunctor (C := C) m
  let := LinearModuleCategory.rightExact_right (C := C) (k := k) m
  let := LinearModuleCategory.linear_right (C := C) (k := k) m
  exact ⟨j.comp o, inferInstanceAs (PreservesFiniteColimits ((column u).ι ⋙ actionRight C m)),
    inferInstanceAs (((column u).ι ⋙ actionRight C m).Linear k)⟩

/-- A simple endofunctor is visible on some column, even for a disconnected
multifusion category and a decomposable module category. -/
theorem exists_visible_column (F : RightExactModuleFunctor C M M k) [Simple F] :
    ∃ (U : C) (_ : Simple U) (u : Retract U (𝟙_ C)) (m : M),
      ¬ IsZero (F.obj.toFunctor.obj ((columnOrbit k u m).obj.toFunctor.obj (columnUnit k u))) := by
  classical
  obtain ⟨m,nz⟩ : ∃ m : M, ¬ IsZero (F.obj.toFunctor.obj m) := by
    by_contra! all
    apply id_nonzero F
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (all m).eq_of_src _ _
  obtain ⟨n,V,s,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) (𝟙_ C)
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let : F.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let L := actionRight C m ⋙ F.obj.toFunctor
  let : L.Additive := inferInstanceAs (actionRight C m ⋙ F.obj.toFunctor).Additive
  obtain ⟨i,hi⟩ : ∃ i, ¬ IsZero (L.obj (V i)) := by
    by_contra! zero
    apply nz
    let t := F.obj.toFunctor.mapIso (λₗ[C] m).symm ≪≫ L.mapIso e ≪≫ L.mapBiproduct V
    apply IsZero.of_iso _ t
    apply (IsZero.iff_id_eq_zero _).mpr
    apply biproduct.hom_ext
    intro i
    exact (zero i).eq_of_tgt _ _
  let u : Retract (V i) (𝟙_ C) :=
    ⟨biproduct.ι V i ≫ e.inv, e.hom ≫ biproduct.π V i, by simp⟩
  exact ⟨V i,s i,u,m,hi⟩

end CatLib.BlockMorita
