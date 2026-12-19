/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:25:56 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteRex

/-! # Yoneda probes under linear postcomposition -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveEvaluation
open CategoryTheory Limits
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe l v
set_option backward.isDefEq.respectTransparency false
variable (k : Type l) [Field k] {M N : Type*} [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [LocallyFinite k M] [Abelian N] [Linear k N]
    (P : M) [Projective P] (p : IsSeparator P)
local notation "R" => RightExactLinearFunctor k M N

open FiniteCopower Opposite
variable (Z : N) {L : Type*} [Category.{v} L] [Abelian L] [Linear k L]
    (J : N ⥤ L) [J.Additive] [J.Linear k]

/-- Postcomposition by a linear functor carries the Yoneda probe to a probe. -/
def postIso : (probe k P Z).obj ⋙ J ≅ (probe k P (J.obj Z)).obj := by
  let V := (linearCoyoneda k M).obj (op P)
  let (x : M) : Module.Finite k (V.obj x) := inferInstanceAs (Module.Finite k (P ⟶ x))
  refine NatIso.ofComponents (fun x =>
    FiniteCopower.mapIso k (V.obj x) Z J (Iso.refl _) (LinearEquiv.refl k _)) ?_
  intro x y f
  apply map_hom_ext k (V.obj x) Z J
  intro v
  change J.map _ ≫ J.map ((ofFunctor k V Z).map f) ≫ _ =
    J.map _ ≫ _ ≫ (ofFunctor k V (J.obj Z)).map f
  rw [← J.map_comp_assoc,ι_ofFunctor_map,map_ι_mapIso_hom,map_ι_mapIso_hom_assoc,
    Iso.refl_hom,Category.id_comp,Category.id_comp,ι_ofFunctor_map]
  rfl

theorem postIso_column :
    J.map (column k P Z) ≫ (postIso k P Z J).hom.app P = column k P (J.obj Z) := by
  unfold postIso column
  dsimp only [NatIso.ofComponents_hom_app]
  erw [map_ι_mapIso_hom,Category.id_comp]
  rfl

variable {P Z k} {H : RightExactLinearFunctor k M N} (e : H.obj ≅ (probe k P Z).obj)

/-- Universal element in the chosen copy of the representing functor. -/
def vector : Z ⟶ H.obj.obj P := column k P Z ≫ e.inv.app P

def probeEquiv (F : R) : (H ⟶ F) ≃ₗ[k] (Z ⟶ F.obj.obj P) := by
  let a : H ≅ probe k P Z := ObjectProperty.isoMk _ e
  let b := (a.homCongr (Iso.refl F)).trans (yoneda k P Z F)
  let t : (H ⟶ F) →ₗ[k] (Z ⟶ F.obj.obj P) := {
    toFun f := vector e ≫ f.hom.app P
    map_add' f g := Preadditive.comp_add _ _ _ (vector e) (f.hom.app P) (g.hom.app P)
    map_smul' r f := Linear.comp_smul _ _ _ _ _ _ }
  have eq : (⇑t) = b := by
    funext f
    change (_ ≫ e.inv.app P) ≫ f.hom.app P = _ ≫ e.inv.app P ≫ f.hom.app P ≫ 𝟙 _
    rw [Category.comp_id,Category.assoc]
  exact LinearEquiv.ofBijective t (by change Function.Bijective (⇑t); rw [eq]; exact b.bijective)

theorem vector_post [PreservesFiniteColimits J] :
    vector (H := (⟨H.obj ⋙ J,rightExactLinear_comp k L H.property
      ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩⟩ : RightExactLinearFunctor k M L))
      (Functor.isoWhiskerRight e J ≪≫ postIso k P Z J) = J.map (vector e) := by
  change column k P (J.obj Z) ≫ (postIso k P Z J).inv.app P ≫ J.map (e.inv.app P) =
    J.map (column k P Z ≫ e.inv.app P)
  rw [← postIso_column k P Z J,Category.assoc,Iso.hom_inv_id_app_assoc,J.map_comp]

end CatLib.ProjectiveEvaluation
