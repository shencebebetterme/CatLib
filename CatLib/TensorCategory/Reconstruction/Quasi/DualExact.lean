/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:47:08 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.DualFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Exactness and faithfulness of the dual quasi-fiber functor (EGNO §5.13)

EGNO 4.2.9 reverses the short exact sequence. On the fibers we reverse it
a second time by taking annihilators. No duals of the other handedness enter.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (F : C ⥤ ModuleCat.{w} k)

instance [F.Faithful] : (quasiDual k F).Faithful where
  map_injective {X Y} {f g} h := by
    apply (rightAdjointMateEquiv X Y).injective
    rw [rightAdjointMateEquiv_apply, rightAdjointMateEquiv_apply]
    apply F.map_injective
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    apply Module.eval_apply_injective k
    refine LinearMap.ext fun φ => ?_
    exact congrArg (fun t : (quasiDual k F).obj X ⟶ (quasiDual k F).obj Y =>
      (show Module.Dual k (F.obj (Yᘁ)) from t.hom φ) y) h

instance [∀ X, FiniteDimensional k (F.obj X)] (X : C) :
    FiniteDimensional k ((quasiDual k F).obj X) := by
  change FiniteDimensional k (Module.Dual k (F.obj (Xᘁ)))
  infer_instance

variable [Abelian C] [MonoidalPreadditive C]

instance [F.Additive] : (quasiDual k F).Additive where
  map_add {X Y} f g := by
    have h : (f + g)ᘁ = fᘁ + gᘁ := by
      simp [rightAdjointMate, Preadditive.add_comp, Preadditive.comp_add]
    change ModuleCat.ofHom (F.map ((f + g)ᘁ)).hom.dualMap = _
    rw [h, F.map_add]
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun y => ?_)
    exact map_add (show Module.Dual k (F.obj (Xᘁ)) from φ)
      ((F.map (fᘁ)).hom y) ((F.map (gᘁ)).hom y)

variable [Linear k C]

instance [MonoidalLinear k C] [F.Linear k] : (quasiDual k F).Linear k where
  map_smul {X Y} f r := by
    have h : (r • f)ᘁ = r • fᘁ := by simp [rightAdjointMate]
    change ModuleCat.ofHom (F.map ((r • f)ᘁ)).hom.dualMap = _
    rw [h, F.map_smul]
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun y => ?_)
    exact map_smul (show Module.Dual k (F.obj (Xᘁ)) from φ) r ((F.map (fᘁ)).hom y)

variable [MultiringCategory k C]

theorem quasiDual_shortExact [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (S : ShortComplex C) (hs : S.ShortExact) : (S.map (quasiDual k F)).ShortExact := by
  have h := (rightDual_shortExact k S hs).map_of_exact F
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (F.map (S.fᘁ)).hom.dualMap = LinearMap.ker (F.map (S.gᘁ)).hom.dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.ker_dualMap_eq_dualAnnihilator_range]
    exact congrArg Submodule.dualAnnihilator h.exact.moduleCat_range_eq_ker.symm
  · exact (ModuleCat.mono_iff_injective _).mpr
      (LinearMap.dualMap_injective_of_surjective (f := (F.map (S.fᘁ)).hom) h.moduleCat_surjective_g)
  · exact (ModuleCat.epi_iff_surjective _).mpr
      (LinearMap.dualMap_surjective_of_injective (f := (F.map (S.gᘁ)).hom) h.moduleCat_injective_f)

/-- The dual functor has all the nonmonoidal properties of a quasi-fiber functor. -/
theorem quasiDualBase (h : IsFiberFunctorBase k F) : IsFiberFunctorBase k (quasiDual k F) := by
  let := h.faithful
  let := h.linear
  let := h.preservesFiniteLimits
  let := h.preservesFiniteColimits
  let := h.finite
  let := F.additive_of_preserves_binary_products
  have he := ((Functor.exact_tfae (quasiDual k F)).out 1 4).mp (quasiDual_shortExact k F)
  exact ⟨inferInstance, inferInstance, he.1, he.2, fun _ => inferInstance⟩

end CatLib.FiberEnd
