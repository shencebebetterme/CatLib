/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:48:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.TensorFunctorReconstruction

/-! # The right adjoint as the internal Hom from the unit -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction

set_option backward.isDefEq.respectTransparency false

namespace TensorFunctor
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)

/-- Postcomposition on the internal Homs `[𝟙,V]` is the action of the right adjoint on maps. -/
theorem unitInternalHom_map {V W : D} (f : V ⟶ W) :
    letI := leftAction F
    (ModuleInternalHom.functor (unitInternalHom a)).map f = R.map f := by
  let := leftAction F
  apply (unitInternalHom a W).homEquiv.injective
  change (unitInternalHom a W).homEquiv
    ((unitInternalHom a W).homEquiv.symm ((unitInternalHom a V).eval ≫ f)) = _
  rw [Equiv.apply_symm_apply, unitInternalHom_eval]
  change ((ρ_ _).hom ≫ a.counit.app V) ≫ f =
    (ρ_ _).hom ≫ (F.map (R.map f) ≫ a.counit.app W) ≫ 𝟙 _
  rw [Category.assoc, Category.comp_id]
  exact congrArg ((ρ_ (F.obj (R.obj V))).hom ≫ ·) (a.counit.naturality f).symm

/-- For `F ⊣ R` with `F` tensor, the internal Hom functor `[𝟙,−]` is naturally `R`. -/
def unitInternalHomIso : letI := leftAction F
    ModuleInternalHom.functor (unitInternalHom a) ≅ R := by
  letI := leftAction F
  exact NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, unitInternalHom_map]

end TensorFunctor

end CatLib
