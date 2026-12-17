/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:22:37 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Bialgebra
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.RingTheory.Bialgebra.Equiv

/-! # Invariance of the reconstructed bialgebra

EGNO 5.2.3. A tensor equivalence equipped with an identification of the
fiber functors gives an isomorphism of the endomorphism algebras in the
opposite direction. The tensor square of the identification ensures that
this map preserves the coproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory Limits MonoidalCategory Functor.Monoidal Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ ModuleCat.{w} k) (G : D ⥤ ModuleCat.{w} k) (E : C ≌ D)
    (i : F ≅ E.functor ⋙ G)

/-- Restrict an endomorphism along `E`, then use `i` to identify the two fibers. -/
def pullback : End G ≃ₐ[k] End F :=
  (endAlgEquivOfPrecomp k E G).trans (endAlgEquivOfIso k i.symm)

theorem pullback_app (a : End G) (X : C) :
    (pullback k F G E i a).asHom.app X =
      i.hom.app X ≫ a.asHom.app (E.functor.obj X) ≫ i.inv.app X := rfl

/-- The comparison intertwines the two endomorphism actions. -/
theorem pullback_intertwine (a : End G) (X : C) :
    (pullback k F G E i a).asHom.app X ≫ i.hom.app X =
      i.hom.app X ≫ a.asHom.app (E.functor.obj X) := by
  rw [pullback_app, Category.assoc, Category.assoc, i.inv_hom_id_app]
  erw [Category.comp_id]

/-- Tensoring the two intertwining identities gives the compatibility on
arbitrary elements of the tensor product of endomorphism algebras. -/
theorem pullback_tensor {X Y : C} (x : F.obj X) (y : F.obj Y) (t : End G ⊗[k] End G) :
    let e := (pullback k F G E i).toAlgHom
    (i.hom.app X ⊗ₘ i.hom.app Y).hom
      (TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y)
        (Algebra.TensorProduct.map e e t)) =
      TensorProduct.map (endEvaluation G (E.functor.obj X) ((i.hom.app X).hom x))
        (endEvaluation G (E.functor.obj Y) ((i.hom.app Y).hom y)) t := by
  dsimp only
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
    exact congrArg₂ (fun u v => u ⊗ₜ[k] v)
      (congrArg (fun f => ModuleCat.Hom.hom f x) (pullback_intertwine k F G E i a X))
      (congrArg (fun f => ModuleCat.Hom.hom f y) (pullback_intertwine k F G E i b Y))

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [G.Monoidal] [E.functor.Monoidal]

/-- The component at the unit is unchanged under the identification. -/
theorem pullback_counit (a : End G) :
    counit k F (pullback k F G E i a) = counit k G a := by
  let j := G.mapIso (εIso E.functor) ≪≫ i.symm.app (𝟙_ C)
  have h : j.hom ≫ (pullback k F G E i a).asHom.app (𝟙_ C) =
      a.asHom.app (𝟙_ D) ≫ j.hom := by
    change (G.map (εIso E.functor).hom ≫ i.inv.app (𝟙_ C)) ≫ _ =
      _ ≫ G.map (εIso E.functor).hom ≫ i.inv.app (𝟙_ C)
    erw [pullback_app, Category.assoc, i.inv_hom_id_app_assoc, a.asHom.naturality_assoc]
  let v := unitEquiv k G 1
  have hv : j.hom.hom v ≠ 0 :=
    (map_ne_zero_iff _ j.toLinearEquiv.injective).mpr
      ((map_ne_zero_iff _ (unitEquiv k G).injective).mpr one_ne_zero)
  apply smul_left_injective k hv
  dsimp only
  rw [← app_unit, ← map_smul, ← app_unit]
  exact congrArg (fun f => ModuleCat.Hom.hom f v) h

variable [i.hom.IsMonoidal]

/-- The tensor law for `i` transports the conjugated endomorphism on two fibers. -/
theorem pullback_conjugation (a : End G) (X Y : C) :
    (μIso F X Y).hom ≫ (pullback k F G E i a).asHom.app (X ⊗ Y) ≫
        (μIso F X Y).inv ≫ (i.hom.app X ⊗ₘ i.hom.app Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (μIso G (E.functor.obj X) (E.functor.obj Y)).hom ≫
        a.asHom.app (E.functor.obj X ⊗ E.functor.obj Y) ≫
          (μIso G (E.functor.obj X) (E.functor.obj Y)).inv := by
  apply (cancel_mono (μ (E.functor ⋙ G) X Y)).mp
  simp only [Category.assoc]
  rw [← NatTrans.IsMonoidal.tensor, μIso_inv, Functor.Monoidal.δ_μ_assoc, pullback_intertwine,
    ← Category.assoc, μIso_hom, NatTrans.IsMonoidal.tensor]
  simp only [comp_μ, μIso_inv, μIso_hom, Category.assoc, Functor.Monoidal.δ_μ_assoc]
  rw [a.asHom.naturality]

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [Abelian D] [Linear k D] [FiniteAbelianCategory k D]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]
    [G.Additive] [G.Linear k] [PreservesFiniteLimits G] [∀ X, FiniteDimensional k (G.obj X)]

/-- The pullback commutes with the coproduct as a map of algebras. -/
theorem pullback_comul :
    let e := (pullback k F G E i).toAlgHom
    (Algebra.TensorProduct.map e e).comp (comul k G) = (comul k F).comp e := by
  dsimp only
  refine AlgHom.ext fun a => tensor₂_ext k F fun X Y x y => ?_
  apply (i.app X ⊗ᵢ i.app Y).toLinearEquiv.injective
  simp only [AlgHom.comp_apply]
  change (i.hom.app X ⊗ₘ i.hom.app Y).hom _ = (i.hom.app X ⊗ₘ i.hom.app Y).hom _
  rw [pullback_tensor, comul_apply, comul_apply]
  exact congrArg (fun f => ModuleCat.Hom.hom f (x ⊗ₜ[k] y))
    (pullback_conjugation k F G E i a X Y).symm

attribute [local instance] bialgebra

/-- EGNO 5.2.3. Equivalent categories over vector spaces yield isomorphic bialgebras. -/
def pullbackBialgEquiv : End G ≃ₐc[k] End F :=
  BialgEquiv.ofAlgEquiv (pullback k F G E i)
    (AlgHom.ext (pullback_counit k F G E i)) (pullback_comul k F G E i)

end CatLib.FiberEnd
