/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:05:04 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneKernelCoend
public import CatLib.CategoryTheory.Abelian.DelignePresentation
public import CatLib.CategoryTheory.Abelian.FiniteOpposite
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint

/-! # Representing a left exact functor on a finite Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits Opposite Category
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v
variable {k : Type v} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  (T : DeligneTensorProduct.{v,v+1} k C D E)
  (V : Dᵒᵖ ⥤ C) [V.Linear k] [PreservesFiniteLimits V]

variable (k) in
def kernelProbe : C × D ⥤ (ModuleCat.{v} k)ᵒᵖ where
  obj P := op (ModuleCat.of k (P.1 ⟶ V.obj (op P.2)))
  map {P Q} f := (ModuleCat.ofHom ((Linear.leftComp k _ f.1).comp
    (Linear.rightComp k _ (V.map f.2.op)))).op
  map_id P := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change 𝟙 _ ≫ x ≫ V.map (𝟙 _) = x
    rw [V.map_id,id_comp,comp_id]
  map_comp {P Q R} f g := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (f.1 ≫ g.1) ≫ x ≫ V.map (g.2.op ≫ f.2.op) =
      f.1 ≫ (g.1 ≫ x ≫ V.map g.2.op) ≫ V.map f.2.op
    rw [V.map_comp,assoc,assoc,assoc]

variable (k) in
def kernelProbeBilinear : RightExactBilinearFunctor k C D (ModuleCat.{v} k)ᵒᵖ := by
  refine ⟨kernelProbe k V,fun Y => ?_,fun X => ?_⟩
  · let F := homToOpposite (k := k) (V.obj (op Y))
    have e : Prod.sectL C Y ⋙ kernelProbe k V = F.obj := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro X X' f
      rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
      apply Quiver.Hom.unop_inj
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change f ≫ x ≫ V.map (𝟙 _) = f ≫ x
      rw [V.map_id,comp_id]
    rw [e]
    exact F.property
  · let H := (linearCoyoneda k C).obj (op X)
    let : PreservesFiniteLimits (H ⋙ forget (ModuleCat.{v} k)) :=
      inferInstanceAs (PreservesFiniteLimits (coyoneda.obj (op X)))
    let : PreservesFiniteLimits H :=
      preservesFiniteLimits_of_reflects_of_preserves H (forget (ModuleCat.{v} k))
    let F := V ⋙ H
    let := preservesFiniteColimits_rightOp F
    have e : Prod.sectR X D ⋙ kernelProbe k V = F.rightOp := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro Y Y' f
      rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
      apply Quiver.Hom.unop_inj
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change 𝟙 _ ≫ x ≫ V.map f.op = x ≫ V.map f.op
      rw [id_comp]
    rw [e]
    exact ⟨inferInstanceAs (PreservesFiniteColimits F.rightOp),
      { map_smul f r := Quiver.Hom.unop_inj (F.map_smul r f.op) }⟩

variable [LocallyFinite k C] [FiniteAbelianCategory k E]

/-- Every left exact linear functor is represented on exterior pairs.
Only the first variable needs finite-dimensional Hom spaces. -/
theorem exists_homKernel : ∃ A : E, Nonempty (T.HomKernel A V) := by
  let B := kernelProbeBilinear k V
  let L := T.lift B
  let W := L.obj.leftOp
  let : PreservesFiniteColimits L.obj := L.property.1
  let : L.obj.Linear k := L.property.2
  let : PreservesFiniteLimits W := preservesFiniteLimits_leftOp L.obj
  let : W.Additive := leftExactFunctor_le_additiveFunctor _ _ _ (inferInstanceAs (PreservesFiniteLimits W))
  let : W.Linear k := { map_smul f r := congrArg Quiver.Hom.unop (L.obj.map_smul r f.unop) }
  let e (x : C × D) : W.obj (op (T.tensor.obj.obj x)) ≅
      ModuleCat.of k (x.1 ⟶ V.obj (op x.2)) := ((T.liftIso B).symm.app x).unop
  let : ∀ Z : Eᵒᵖ, FiniteDimensional k (W.obj Z) := by
    intro Z
    obtain ⟨x,f,hf⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) Z.unop)
    let m := W.map f.op ≫ (e x).hom
    exact FiniteDimensional.of_injective m.hom ((ModuleCat.mono_iff_injective m).mp inferInstance)
  let := FiniteAbelianCategory.op k (C := E)
  obtain ⟨A,b,hb⟩ := FiniteLeftAdjoint.vectorFunctor_represented k W
  let o (P : E) : (P ⟶ A.unop) ≃ₗ[k] (A ⟶ op P) := {
    toFun f := f.op
    invFun f := f.unop
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine ⟨A.unop,⟨{
    equiv := fun X Y => (o _).trans ((b _).trans (e (X,Y)).toLinearEquiv)
    natural := ?_ }⟩⟩
  intro X X' Y Y' a d g
  let x := a ×ₘ d
  let t := b _ g.op
  change (e (X',Y')).hom.hom (b _ (g.op ≫ (T.tensor.obj.map x).op)) =
    a ≫ (e (X,Y)).hom.hom t ≫ V.map d.op
  rw [hb]
  have w : W.map (T.tensor.obj.map x).op ≫ (e (X',Y')).hom =
      (e (X,Y)).hom ≫ (B.obj.map x).unop :=
    congrArg Quiver.Hom.unop ((T.liftIso B).inv.naturality x).symm
  exact congrArg (fun r => ModuleCat.Hom.hom r t) w

end CatLib.DeligneTensorProduct
