/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:46:45 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TwistPullback
public import CatLib.HopfAlgebra.ModuleRep.TwistBraided

/-! # Comparing the universal R-matrices across a tensor equivalence

On a fiber functor with tensorator `J`, the crossing has coefficient
`(J₂₁)⁻¹ R J`. The monoidal isomorphism to the composite fiber functor
intertwines the resulting operators, hence identifies their coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.BialgebraTwist
open CategoryTheory MonoidalCategory Functor.LaxMonoidal FiniteModuleRep TensorLeg
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A H : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [Ring H] [HopfAlgebra k H] (J : BialgebraTwist k A)
    (p : QuasitriangularStructure k A) (q : QuasitriangularStructure k H)
    (E : FiniteModuleRep k A ≌ FiniteModuleRep k H) [E.functor.Monoidal]
    (i : J.fiber.F ≅ E.functor ⋙ forget k H) [i.hom.IsMonoidal]

/-- The crossing on the underlying vector spaces after changing the tensorator. -/
def twistedCross (X Y : FiniteModuleRep k A) : X.V ⊗ Y.V ⟶ Y.V ⊗ X.V :=
  ModuleCat.ofHom (ModuleRep.cross X.asModuleRep Y.asModuleRep (twistR J.val p.R).val)

theorem twistedCross_tensor (X Y : FiniteModuleRep k A) :
    J.twistedCross p X Y ≫ μ J.fiber.F Y X =
      μ J.fiber.F X Y ≫ (braidingIso p X Y).hom.hom :=
  ModuleCat.hom_ext (LinearMap.ext fun z =>
    (ModuleRep.twist_cross p (J := J.val) X.asModuleRep Y.asModuleRep z).symm)

theorem tensor_comparison (X Y : FiniteModuleRep k A) :
    μ J.fiber.F X Y ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (μ E.functor X Y).hom := by
  have h := NatTrans.IsMonoidal.tensor (τ := i.hom) X Y
  change _ = _ ≫ 𝟙 _ ≫ (μ E.functor X Y).hom at h
  rwa [Category.id_comp] at h

variable (hb : ∀ X Y, μ E.functor X Y ≫ E.functor.map (braidingIso p X Y).hom =
    (braidingIso q (E.functor.obj X) (E.functor.obj Y)).hom ≫ μ E.functor Y X)

include hb in
/-- The fiber isomorphism intertwines the two crossings. -/
theorem compare_crossing (X Y : FiniteModuleRep k A) :
    J.twistedCross p X Y ≫ (i.hom.app Y ⊗ₘ i.hom.app X) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫
        (braidingIso q (E.functor.obj X) (E.functor.obj Y)).hom.hom := by
  let : IsIso (μ E.functor Y X).hom :=
    inferInstanceAs (IsIso ((forget k H).map (μ E.functor Y X)))
  have nat := i.hom.naturality (braidingIso p X Y).hom
  change (braidingIso p X Y).hom.hom ≫ i.hom.app (Y ⊗ X) =
    i.hom.app (X ⊗ Y) ≫ (E.functor.map (braidingIso p X Y).hom).hom at nat
  have he := congrArg FiniteModuleRep.Hom.hom (hb X Y)
  rw [comp_hom, comp_hom] at he
  apply (cancel_mono (μ E.functor Y X).hom).mp
  rw [Category.assoc, ← J.tensor_comparison E i, ← Category.assoc, J.twistedCross_tensor,
    Category.assoc, nat, ← Category.assoc, J.tensor_comparison E i, Category.assoc, he,
    Category.assoc]

include hb in
/-- The reconstructed isomorphism takes the universal R-matrix of `H`
to the twist of the one of `A`, in the convention of EGNO 9.9.28. -/
theorem pullback_R [FiniteDimensional k A] [FiniteDimensional k H] :
    let e := (J.pullbackAlg E i).toLinearMap
    TensorProduct.map e e q.R.val = (twistR J.val p.R).val := by
  dsimp only
  apply tensorAction_ext k A
  intro X Y
  refine LinearMap.ext fun z => ?_
  apply (i.app X ⊗ᵢ i.app Y).toLinearEquiv.injective
  apply (TensorProduct.comm k (E.functor.obj X).V (E.functor.obj Y).V).injective
  change TensorProduct.comm _ _ _ ((i.hom.app X ⊗ₘ i.hom.app Y).hom _) =
    TensorProduct.comm _ _ _ ((i.hom.app X ⊗ₘ i.hom.app Y).hom _)
  rw [J.pullback_tensor]
  have h := congrArg (fun f => ModuleCat.Hom.hom f z) (J.compare_crossing p q E i hb X Y)
  change TensorProduct.map (i.hom.app Y).hom (i.hom.app X).hom
      (TensorProduct.comm k X.V Y.V (X.tensorAction Y (twistR J.val p.R).val z)) =
    TensorProduct.comm k (E.functor.obj X).V (E.functor.obj Y).V
      ((E.functor.obj X).tensorAction (E.functor.obj Y) q.R.val
        ((i.hom.app X ⊗ₘ i.hom.app Y).hom z)) at h
  exact h.symm.trans (TensorProduct.map_comm (i.hom.app Y).hom (i.hom.app X).hom _)

end CatLib.BialgebraTwist
