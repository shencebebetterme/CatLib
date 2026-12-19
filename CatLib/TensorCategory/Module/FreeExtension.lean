/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:15:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreePresentation

/-! # Extending a right exact functor from the generating slice -/

@[expose] public section
noncomputable section
namespace CatLib.FreeModulePresentation
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CategoryTheory.Prod
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C N]
    [Abelian C] [Abelian M] [Abelian N] [Linear k C] [Linear k M] [Linear k N]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
variable {I : M ⥤ N} (h : IsFree.{v,u} k C I)
    (l : ∀ X : C, rightExactLinear k N N (actionLeft N X))
    (l' : ∀ X : C, rightExactLinear k P P (actionLeft P X))


include h l l' in
/-- The ordinary Deligne lift of an equivariant family is a module functor. -/
theorem IsFree.hasLineator (G : M ⥤ P) (H : N ⥤ P) (r : rightExactLinear k N P H)
    (e : pair C I ⋙ H ≅ pair C G) : Nonempty (H.LeftLinear C) := by
  let t (X : C) : H ⋙ actionLeft P X ≅ actionLeft N X ⋙ H :=
    h.product.extendIsoTo (rightExactLinear_comp k P r (l' X))
      (rightExactLinear_comp k P (l X) r) (onPairs G H e X)
  let F (m : M) := orbit (C := C) I m
  let V (m : M) := orbit (C := C) G m
  let a (m : M) : (F m).toFunctor ⋙ H ≅ (V m).toFunctor :=
    NatIso.ofComponents (fun X => e.app (X,m)) (by
      intro X Y f
      have q := e.hom.naturality (f ×ₘ 𝟙 m)
      simpa only [Functor.comp_map,pair,
        CategoryTheory.Functor.map_id,actionHom_id] using! q)
  have fac (m : M) (X Y : C) :
      (t X).hom.app ((F m).toFunctor.obj Y) ≫ H.map (μₗ (F m).toFunctor X Y) ≫
        (a m).hom.app (X ⊙ₗ Y) =
      X ⊴ₗ (a m).hom.app Y ≫ μₗ (V m).toFunctor X Y := by
    change (t X).hom.app (h.product.tensor.obj.obj (Y,m)) ≫ _ = _
    unfold t
    rw [DeligneTensorProduct.extendIsoTo_app]
    exact ModuleFunctor.inducedLineator_app H (F m) (V m) (fun Y => e.app (Y,m)) X Y
  exact ⟨leftLinearOfGenerators h.product.tensor.obj.obj h.product.hom_ext H r l l' t
    (fun {_ _} f y => SliceLineator.naturality _ _ H (a y.2) t (fac y.2) f y.1)
    (fun A B y => SliceLineator.associativity _ _ H (a y.2) t (fac y.2) A B y.1)
    (fun y => SliceLineator.unit _ _ H (a y.2) t (fac y.2) y.1)⟩

/-- Restriction to the free generators, with values in right exact linear functors. -/
def IsFree.restrict : RightExactModuleFunctor C N P k ⥤ RightExactLinearFunctor k M P where
  obj H := ⟨I ⋙ H.obj.toFunctor,rightExactLinear_comp k P h.slice H.property⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft I f.hom.hom)

def atUnit (G : M ⥤ P) : Prod.sectR (𝟙_ C) M ⋙ pair C G ≅ G :=
  NatIso.ofComponents (fun m => λₗ[C] (G.obj m)) (by
    intro m n f
    change (𝟙 (𝟙_ C) ⊙ₗₘ G.map f) ≫ _ = _
    rw [id_actionHom]
    exact (actionUnitIso_hom_naturality _).symm)

include l l' in
theorem IsFree.essSurj (r : ∀ n : P, rightExactLinear k C P (actionRight C n)) :
    (h.restrict (P := P)).EssSurj := by
  constructor
  intro G
  let B : RightExactBilinearFunctor k C M P := ⟨_,pair_rex G.obj G.property l' r⟩
  let H := h.product.lift B
  let e : pair C I ⋙ H.obj ≅ pair C G.obj := h.product.liftIso B
  obtain ⟨lin⟩ := h.hasLineator l l' G.obj H.obj H.property e
  let V : RightExactModuleFunctor C N P k :=
    ⟨{ toFunctor := H.obj, linear := lin }, H.property⟩
  exact ⟨V,⟨ObjectProperty.isoMk _ <|
    Functor.isoWhiskerRight (atUnit (C := C) I).symm H.obj ≪≫
    Functor.isoWhiskerLeft (Prod.sectR (𝟙_ C) M) e ≪≫ atUnit G.obj⟩⟩

end CatLib.FreeModulePresentation
