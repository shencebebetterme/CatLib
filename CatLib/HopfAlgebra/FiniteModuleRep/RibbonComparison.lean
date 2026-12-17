/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:31:33 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonRestriction
public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonPullback

/-! # Recovering R and v from a braided equivalence over vector spaces

For EGNO 8.11.2, the monoidal identification of the two fiber functors
intertwines the crossings as maps of vector spaces. Removing the flip
identifies the two universal R-matrices. The components of the twist
recover the inverse ribbon elements by the same argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)
open Functor.LaxMonoidal

section Comparison

variable (E : FiniteModuleRep k H ≌ FiniteModuleRep k H) [E.functor.Monoidal]
    (i : forget k H ≅ E.functor ⋙ forget k H) [i.hom.IsMonoidal]
local notation "C" => FiniteModuleRep k H

theorem fiber_tensor (X Y : C) :
    i.hom.app (X ⊗ Y) = (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (μ E.functor X Y).hom := by
  have h := NatTrans.IsMonoidal.tensor (τ := i.hom) X Y
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ (μ E.functor X Y).hom at h
  rw [Category.id_comp, Category.id_comp] at h
  exact h

/-- A braided equivalence over vector spaces identifies the two crossing operators. -/
theorem fiber_crossing (hb : ∀ X Y, μ E.functor X Y ≫ E.functor.map (braidingIso q X Y).hom =
    (braidingIso q (E.functor.obj X) (E.functor.obj Y)).hom ≫ μ E.functor Y X) (X Y : C) :
    (braidingIso q X Y).hom.hom ≫ (i.hom.app Y ⊗ₘ i.hom.app X) =
    (i.hom.app X ⊗ₘ i.hom.app Y) ≫
      (braidingIso q (E.functor.obj X) (E.functor.obj Y)).hom.hom := by
  have h := i.hom.naturality (braidingIso q X Y).hom
  change (braidingIso q X Y).hom.hom ≫ i.hom.app (Y ⊗ X) =
    i.hom.app (X ⊗ Y) ≫ (E.functor.map (braidingIso q X Y).hom).hom at h
  have he := congrArg FiniteModuleRep.Hom.hom (hb X Y)
  rw [comp_hom, comp_hom] at he
  rw [fiber_tensor, fiber_tensor, Category.assoc (i.hom.app X ⊗ₘ _), he,
    ← Category.assoc, ← Category.assoc (i.hom.app X ⊗ₘ _)] at h
  let : IsIso (μ E.functor Y X).hom :=
    inferInstanceAs (IsIso ((forget k H).map (μ E.functor Y X)))
  exact (cancel_mono (μ E.functor Y X).hom).mp h

variable [FiniteDimensional k H]

theorem pullback_preservesR (hb : ∀ X Y, μ E.functor X Y ≫ E.functor.map (braidingIso q X Y).hom =
    (braidingIso q (E.functor.obj X) (E.functor.obj Y)).hom ≫ μ E.functor Y X) :
    q.PreservesR (pullbackAut k H E i) := by
  apply tensorAction_ext k H
  intro X Y
  refine LinearMap.ext fun z => ?_
  apply (i.app X ⊗ᵢ i.app Y).toLinearEquiv.injective
  apply (TensorProduct.comm k (E.functor.obj X).V (E.functor.obj Y).V).injective
  change TensorProduct.comm _ _ _ ((i.hom.app X ⊗ₘ i.hom.app Y).hom _) =
    TensorProduct.comm _ _ _ ((i.hom.app X ⊗ₘ i.hom.app Y).hom _)
  rw [pullbackAut_tensor]
  have h := congrArg (fun f => ModuleCat.Hom.hom f z) (fiber_crossing q E i hb X Y)
  change TensorProduct.map (i.hom.app Y).hom (i.hom.app X).hom
      (TensorProduct.comm k X.V Y.V (X.tensorAction Y q.R.val z)) =
    TensorProduct.comm k (E.functor.obj X).V (E.functor.obj Y).V
      ((E.functor.obj X).tensorAction (E.functor.obj Y) q.R.val
        ((i.hom.app X ⊗ₘ i.hom.app Y).hom z)) at h
  exact h.symm.trans (TensorProduct.map_comm (i.hom.app Y).hom (i.hom.app X).hom _)

theorem pullback_ribbon {r s : q.RibbonElement}
    (ht : letI := braidedCategory q
          letI := rigidCategory q.antipode_bijective
          ∀ X, E.functor.map (r.toRibbonStructure.θ.hom.app X) =
            s.toRibbonStructure.θ.hom.app (E.functor.obj X)) :
    pullbackAut k H E i s.v.val = r.v.val := by
  let := braidedCategory q
  let := rigidCategory q.antipode_bijective
  have he : pullbackAut k H E i s.v.inv = r.v.inv := by
    apply action_ext k H
    intro X
    refine LinearMap.ext fun x => ?_
    apply (i.app X).toLinearEquiv.injective
    change (i.hom.app X).hom _ = (i.hom.app X).hom _
    rw [pullbackAut_apply]
    have h := i.hom.naturality (r.toRibbonStructure.θ.hom.app X)
    change (r.toRibbonStructure.θ.hom.app X).hom ≫ i.hom.app X =
      i.hom.app X ≫ (E.functor.map (r.toRibbonStructure.θ.hom.app X)).hom at h
    rw [ht] at h
    exact congrArg (fun f => ModuleCat.Hom.hom f x) h.symm
  exact left_inv_eq_right_inv (a := r.v.inv)
    (by rw [← he, ← map_mul, s.v.val_inv, map_one]) r.v.inv_val

end Comparison

/-- The two independently defined equivalence relations agree on corresponding
structures. Finite dimensionality is used only for the reverse implication. -/
theorem ribbonFiberEquivalent_iff [FiniteDimensional k H] (r s : q.RibbonElement) :
    q.RibbonFiberEquivalent r.toRibbonStructure s.toRibbonStructure ↔ q.RibbonIsomorphic r s := by
  refine ⟨?_, ribbonFiberEquivalent_of_isomorphic q⟩
  let := braidedCategory q
  let := rigidCategory q.antipode_bijective
  rintro ⟨E, _, b, ⟨i, hi⟩, ht⟩
  apply q.ribbonIsomorphic_equivalence.symm
  exact ⟨pullbackAut k H E i,
    pullback_preservesR q E i (Functor.LaxBraided.braided (F := E.functor)), pullback_ribbon q E i ht⟩

end CatLib.QuasitriangularStructure
