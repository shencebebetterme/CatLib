/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:00:04 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSectorCrossing

/-! # Relative products with the induced right action

The positive normalization recovers the right lineator from the left
lineator and the balancing. The same pairings therefore give relative
products of modules over the braided category.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C)
    {M N L : PicardModule k C}
local notation "P" => Center.ofBraided C

/-- The compatibility condition on an actual balanced pairing. -/
def IsModuleProduct (V : BimoduleTensorProduct.{u,max z u} k C C C
    M.fusionBimodule.carrier N.fusionBimodule.carrier L.fusionBimodule.carrier) : Prop :=
  ∀ (m : M.fusionBimodule.carrier) (X : C) (n : N.fusionBimodule.carrier),
    (V.outer.rightIso m n X).hom = (V.outer.leftIso X m n).hom ≫
      (V.tensor.obj.balance m X n).hom

/-- A central comparison gives a product of modules exactly when it respects
the normalized positive sections of the three modules. -/
theorem isModuleProduct_iff_of_realizes
    (p : BraidedAut.SectionIso (transportFunctor.{u,z} k C) P
      (BraidedAut.trivial (PicardModule k C) k C))
    (hp : NormalizedPositive.{u,z} k C p)
    {V : BimoduleTensorProduct.{u,max z u} k C C C
      M.fusionBimodule.carrier N.fusionBimodule.carrier L.fusionBimodule.carrier}
    {v : M.centralTransport ⋙ N.centralTransport ≅ L.centralTransport}
    (r : V.Realizes M.translation N.translation L.translation v) :
    IsModuleProduct.{u,z} V ↔ ∀ X,
      v.hom.app ((P).obj X) ≫ (p.iso L).hom.app X =
        N.centralTransport.map ((p.iso M).hom.app X) ≫ (p.iso N).hom.app X := by
  have eq (X : C) (g : L.centralTransport.obj ((P).obj X) ⟶ (P).obj X)
      (w : v.hom.app ((P).obj X) ≫ g =
        N.centralTransport.map ((p.iso M).hom.app X) ≫ (p.iso N).hom.app X)
      (m : M.fusionBimodule.carrier) (n : N.fusionBimodule.carrier) :
      (L.translation.iso ((P).obj X) (V.tensor.obj.toFunctor.obj (m,n))).hom ≫
        g.f ⊵ₗ V.tensor.obj.toFunctor.obj (m,n) ≫ (V.outer.rightIso m n X).hom =
      (V.outer.leftIso X m n).hom ≫ (V.tensor.obj.balance m X n).hom := by
    let Z := (P).obj X
    let x := V.tensor.obj.toFunctor.obj (m,n)
    have q := r.section_product (𝟙 Z) ((p.iso M).hom.app X) ((p.iso N).hom.app X)
      g (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact w) m n
    change (𝟙 X) ⊵ₗ x ≫ (L.translation.iso Z x).hom ≫ g.f ⊵ₗ x ≫
      (V.outer.rightIso m n X).hom = (V.outer.leftIso X m n).hom ≫ V.tensor.obj.contract X
        ((M.translation.iso Z m).hom ≫ ((p.iso M).hom.app X).f ⊵ₗ m)
        ((N.translation.iso Z n).hom ≫ ((p.iso N).hom.app X).f ⊵ₗ n) at q
    erw [id_actionHomLeft, Category.id_comp, hp M X m, hp N X n, BalancedBifunctor.contract_eq,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at q
    exact q
  constructor
  · intro h X
    let Z := (P).obj X
    let g := v.inv.app Z ≫ N.centralTransport.map ((p.iso M).hom.app X) ≫ (p.iso N).hom.app X
    have w : v.hom.app Z ≫ g =
        N.centralTransport.map ((p.iso M).hom.app X) ≫ (p.iso N).hom.app X :=
      v.hom_inv_id_app_assoc _ _
    rw [← w]
    congr 1
    apply Center.ext
    apply positive_ext.{u,z} L
    let F := curriedAction C L.fusionBimodule.carrier
    let a := F.map ((p.iso L).hom.app X).f
    let b := F.map g.f
    let (Y : C) : Limits.PreservesFiniteColimits (actionLeft L.fusionBimodule.carrier Y) :=
      (L.fusionBimodule.leftBy Y).1
    let (Y : C) : (actionLeft L.fusionBimodule.carrier Y).Linear k :=
      (L.fusionBimodule.leftBy Y).2
    suffices a = b from fun x => NatTrans.congr_app this x
    apply V.toRelativeDeligneTensorProduct.natTrans_ext
    intro m n
    let x := V.tensor.obj.toFunctor.obj (m,n)
    change ((p.iso L).hom.app X).f ⊵ₗ x = g.f ⊵ₗ x
    apply (cancel_epi (L.translation.iso Z x).hom).mp
    apply (cancel_mono (V.outer.rightIso m n X).hom).mp
    erw [hp L X x, Category.id_comp, Category.assoc, eq X g w m n]
    exact h m X n
  · intro w m X n
    have q := eq X _ (w X) m n
    erw [← Category.assoc, hp L X _, Category.id_comp] at q
    exact q

/-- Any pairing realizing a multiplication on the center with the
prescribed action at the target has the induced right lineator. -/
theorem isModuleProduct_of_realizes
    (f : M.product N ⟶ L)
    (V : BimoduleTensorProduct.{u,max z u} k C C C
      M.fusionBimodule.carrier N.fusionBimodule.carrier L.fusionBimodule.carrier)
    (r : letI := monoidal k C nd
         V.Realizes M.translation N.translation L.translation
           ((coherentTransport.{u,z} nd).mul M N ≪≫ (transportFunctor.{u,z} k C).mapIso (asIso f))) :
    IsModuleProduct.{u,z} V := by
  let := monoidal k C nd
  obtain ⟨p,h,hp⟩ := coherentTransport_normalized.{u,z} nd
  apply (isModuleProduct_iff_of_realizes.{u,z} p hp r).mpr
  intro X
  let Z := (P).obj X
  have w := h.mul_hom (M := M) (N := N) f X
  change (((coherentTransport.{u,z} nd).mul M N).hom ≫
    (transportFunctor.{u,z} k C).map f).app Z ≫
      L.centralTransport.map ((P).map (𝟙 X ≫ 𝟙 X)) ≫ (p.iso L).hom.app X = _ at w
  erw [Category.id_comp, CategoryTheory.Functor.map_id,
    Category.id_comp] at w
  exact w

/-- The product of two Picard modules is a relative product of modules. -/
theorem relativeProduct_isModuleProduct :
    IsModuleProduct.{u,z} (relativeProduct.{u,z} nd M N) := by
  let := monoidal k C nd
  apply isModuleProduct_of_realizes.{u,z} nd (𝟙 _)
  have h : (transportFunctor.{u,z} k C).mapIso (asIso (𝟙 (M.product N))) = Iso.refl _ :=
    Iso.ext ((transportFunctor.{u,z} k C).map_id _)
  erw [h,Iso.trans_refl]
  exact relativeProduct_realizes.{u,z} nd M N

/-- The tensorator of a Picard-valued action yields a relative product
of modules with the same two-sided compatibility. -/
theorem sectorTensor_isModuleProduct {G : Type*} [Group G] (F : Discrete G ⥤ PicardModule k C)
    [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F] (a b : G) :
    IsModuleProduct.{u,z} (sectorTensor.{u,z} nd F a b) :=
  letI := monoidal k C nd
  isModuleProduct_of_realizes.{u,z} nd (Functor.LaxMonoidal.μ F (Discrete.mk a) (Discrete.mk b)) _
    (sectorTensor_realizes.{u,z} nd F a b)

end CatLib.PicardModule
