/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:18:36 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneYoneda

/-! # The exterior Hom formula without projectives (EGNO 1.11.2(iv))

For fixed `X, Y`, the functor `Hom(-,X) ⊗ Hom(-,Y)` is separately right
exact into opposite vector spaces. Extend it to the product by universality.
The tensor of the identities recovers the inverse to the canonical map.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe v l

/-- Vector-space tensor product in the opposite category. -/
def vectorTensorOpposite (k : Type l) [Field k] :
    RightExactBilinearFunctor k (ModuleCat.{v} k)ᵒᵖ (ModuleCat.{v} k)ᵒᵖ
      (ModuleCat.{v} k)ᵒᵖ := by
  let (M : (ModuleCat.{v} k)ᵒᵖ) : Projective M :=
    Injective.injective_iff_projective_op.mp (vector_injective M.unop)
  let B := (vectorTensor.{v} k).obj
  let G : (ModuleCat.{v} k)ᵒᵖ × (ModuleCat.{v} k)ᵒᵖ ⥤ (ModuleCat.{v} k)ᵒᵖ :=
    { obj := fun p => op (B.obj (p.1.unop, p.2.unop))
      map := fun f => (B.map (f.1.unop ×ₘ f.2.unop)).op
      map_id := fun p => congrArg Quiver.Hom.op (B.map_id (p.1.unop,p.2.unop))
      map_comp := fun f g => congrArg Quiver.Hom.op
        (B.map_comp (g.1.unop ×ₘ g.2.unop) (f.1.unop ×ₘ f.2.unop)) }
  refine ⟨G, ?_, ?_⟩
  · intro Y
    let F := Prod.sectL (ModuleCat.{v} k)ᵒᵖ Y ⋙ G
    let L := Prod.sectL (ModuleCat.{v} k) Y.unop ⋙ B
    let : L.Additive := (vectorTensor k).additiveLeft Y.unop
    let : L.Linear k := ((vectorTensor k).property.1 Y.unop).2
    let : F.Additive := ⟨fun {X Z} {f g} => Quiver.Hom.unop_inj (L.map_add (f := f.unop) (g := g.unop))⟩
    exact ⟨(exact_of_all_projective F).2,
      { map_smul f r := Quiver.Hom.unop_inj (L.map_smul r f.unop) }⟩
  · intro X
    let F := Prod.sectR X (ModuleCat.{v} k)ᵒᵖ ⋙ G
    let L := Prod.sectR X.unop (ModuleCat.{v} k) ⋙ B
    let : L.Additive := (vectorTensor k).additiveRight X.unop
    let : L.Linear k := ((vectorTensor k).property.2 X.unop).2
    let : F.Additive := ⟨fun {Y Z} {f g} => Quiver.Hom.unop_inj (L.map_add (f := f.unop) (g := g.unop))⟩
    exact ⟨(exact_of_all_projective F).2,
      { map_smul f r := Quiver.Hom.unop_inj (L.map_smul r f.unop) }⟩

variable {k : Type l} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)

/-- The two-variable representable as a bifunctor to opposite vector spaces. -/
def homTensorOpposite (k : Type l) [Field k] {A B : Type*} [Category.{v} A] [Category.{v} B]
    [Abelian A] [Abelian B] [Linear k A] [Linear k B] (X : A) (Y : B) :
    RightExactBilinearFunctor k A B (ModuleCat.{v} k)ᵒᵖ :=
  (vectorTensorOpposite k).precompose (homToOpposite X) (homToOpposite Y)

variable (X : C) (Y : D)
local notation "J" => T.tensor.obj
local notation "B" => homTensorOpposite k X Y
local notation "F" => T.lift B
local notation "α" => T.liftIso B
local notation "R" => homToOpposite (k := k) (T.tensor.obj.obj (X,Y))

/-- The canonical comparison is natural in the source variables. -/
def homTensorComparison : J ⋙ (R).obj ⟶ (B).obj where
  app W := (ModuleCat.ofHom (T.tensor.mapTensor W.1 X W.2 Y)).op
  naturality := by
    intro U V a
    apply Quiver.Hom.unop_inj
    refine ModuleCat.hom_ext (TensorProduct.ext' fun (f : V.1 ⟶ X) (g : V.2 ⟶ Y) => ?_)
    change (J).map a ≫ T.tensor.mapTensor V.1 X V.2 Y (f ⊗ₜ[k] g) =
      T.tensor.mapTensor U.1 X U.2 Y ((a.1 ≫ f) ⊗ₜ[k] (a.2 ≫ g))
    rw [RightExactBilinearFunctor.mapTensor_tmul, RightExactBilinearFunctor.mapTensor_tmul,
      ← Functor.map_comp]
    rfl

/-- The comparison extends to every object by the universal property. -/
def extendedHomTensorComparison : (R).obj ⟶ (F).obj :=
  (T.existsUnique_natTrans (G := R) (H := F) (T.homTensorComparison X Y ≫ (α).inv)).choose

theorem extendedHomTensorComparison_app (P : C) (Q : D) :
    (T.extendedHomTensorComparison X Y).app ((J).obj (P,Q)) =
      (T.homTensorComparison X Y).app (P,Q) ≫ (α).inv.app (P,Q) :=
  NatTrans.congr_app
    (T.existsUnique_natTrans (G := R) (H := F)
      (T.homTensorComparison X Y ≫ (α).inv)).choose_spec.1 (P,Q)

attribute [local instance] Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-- EGNO 1.11.2(iv). The canonical map is bijective for arbitrary abelian
factors and any abelian realization of their Deligne product. -/
theorem mapTensor_bijective_of_universal (P : C) (Q : D) :
    Function.Bijective (T.tensor.mapTensor P X Q Y) := by
  let : PreservesFiniteColimits (F).obj := (F).property.1
  let : (F).obj.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let u := ((α).hom.app (X,Y)).unop.hom (𝟙 X ⊗ₜ[k] 𝟙 Y)
  let extract (d : (J).obj (P,Q) ⟶ (J).obj (X,Y)) :=
    ((α).inv.app (P,Q)).unop.hom (((F).obj.map d).unop.hom u)
  have hu : ((α).inv.app (X,Y)).unop.hom u = 𝟙 X ⊗ₜ[k] 𝟙 Y :=
    congrArg (fun a => (ModuleCat.Hom.hom (Quiver.Hom.unop a)) (𝟙 X ⊗ₜ[k] 𝟙 Y)) ((α).inv_hom_id_app (X,Y))
  have hinv (z : (P ⟶ X) ⊗[k] (Q ⟶ Y)) :
      extract (T.tensor.mapTensor P X Q Y z) = z := by
    induction z with
    | add z t hz ht =>
      rw [map_add]
      unfold extract at *
      rw [Functor.map_add, unop_add, ModuleCat.hom_add, LinearMap.add_apply, map_add, hz, ht]
    | tmul f g =>
      rw [RightExactBilinearFunctor.mapTensor_tmul]
      have h := congrArg (fun a => (ModuleCat.Hom.hom (Quiver.Hom.unop a)) u)
        ((α).inv.naturality (f ×ₘ g))
      change ((B).obj.map (f ×ₘ g)).unop.hom (((α).inv.app (X,Y)).unop.hom u) =
        extract ((J).map (f ×ₘ g)) at h
      rw [← h, hu]
      change (f ≫ 𝟙 X) ⊗ₜ[k] (g ≫ 𝟙 Y) = _
      rw [Category.comp_id, Category.comp_id]
  refine ⟨Function.LeftInverse.injective (g := extract) hinv, fun d => ⟨extract d, ?_⟩⟩
  have n := congrArg (fun a => (ModuleCat.Hom.hom (Quiver.Hom.unop a)) u)
    ((T.extendedHomTensorComparison X Y).naturality d)
  rw [T.extendedHomTensorComparison_app X Y P Q,
    T.extendedHomTensorComparison_app X Y X Y] at n
  change d ≫ T.tensor.mapTensor X X Y Y (((α).inv.app (X,Y)).unop.hom u) =
    T.tensor.mapTensor P X Q Y (extract d) at n
  rw [hu, RightExactBilinearFunctor.mapTensor_tmul,
    show 𝟙 X ×ₘ 𝟙 Y = 𝟙 (X,Y) from rfl, (J).map_id, Category.comp_id] at n
  exact n.symm

/-- Exterior products of arrows give the Hom equivalence. -/
def exteriorHomEquiv (P X : C) (Q Y : D) :
    ((P ⟶ X) ⊗[k] (Q ⟶ Y)) ≃ₗ[k] ((J).obj (P,Q) ⟶ (J).obj (X,Y)) :=
  LinearEquiv.ofBijective _ (T.mapTensor_bijective_of_universal X Y P Q)

@[simp] theorem exteriorHomEquiv_tmul {P X : C} {Q Y : D} (f : P ⟶ X) (g : Q ⟶ Y) :
    T.exteriorHomEquiv P X Q Y (f ⊗ₜ[k] g) = (J).map (f ×ₘ g) :=
  T.tensor.mapTensor_tmul f g

/-- Full faithfulness of the universal extension makes the given
bifunctor's canonical map on tensor products of Hom spaces bijective.
No projectivity or semisimplicity is required. -/
theorem mapTensor_bijective_of_fullyFaithful_lift
    {A : Type (max (v+1) l)} [Category.{v} A] [Abelian A] [Linear k A]
    (H : RightExactBilinearFunctor k C D A) (h : (T.lift H).obj.FullyFaithful)
    (P X : C) (Q Y : D) : Function.Bijective (H.mapTensor P X Q Y) := by
  let L := T.lift H
  let : L.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ L.property.1
  let : L.obj.Linear k := L.property.2
  let a := T.liftIso H
  let e := T.exteriorHomEquiv P X Q Y ≪≫ₗ LinearEquiv.ofBijective (L.obj.mapLinearMap k)
    h.homEquiv.bijective ≪≫ₗ Linear.homCongr k (a.app (P,Q)) (a.app (X,Y))
  have eq : H.mapTensor P X Q Y = e.toLinearMap := by
    apply TensorProduct.ext'
    intro f g
    simp only [RightExactBilinearFunctor.mapTensor_tmul, e, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, exteriorHomEquiv_tmul, Linear.homCongr_apply]
    change _ = (a.inv.app _ ≫ (T.tensor.obj ⋙ (T.lift H).obj).map (f ×ₘ g)) ≫ a.hom.app _
    rw [Category.assoc, a.hom.naturality, Iso.inv_hom_id_app_assoc]
  rw [eq]
  exact e.bijective

end CatLib.DeligneTensorProduct
