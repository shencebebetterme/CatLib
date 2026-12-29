/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:18:25 +08:00
-/
module

public import CatLib.TensorCategory.Center.TranslationUniqueness
public import CatLib.TensorCategory.Center.TranslationRealization

/-! # Recover the center comparison from its coherent translations -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false


variable {k : Type*} [Field k] {C D M : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [Category* M] [Abelian M]
    [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (t : MoritaDualEquivalence (C := C) (D := D) k M)
    {F : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal]
attribute [local instance] actionLeft_preservesFiniteColimits
local notation "J" => DualModuleCategory.centerAction C M k
local notation "R" => t.equiv.functor
local notation "K" => FusionCenter.mapEquivalence (R)
local notation "B" => DualModuleCategory C M k

/-- A comparison satisfying the two action equations and the tensor
equation is precisely a monoidal isomorphism of the center functors. -/
theorem comparison_of_translation
    (h : letI := t.rightAction
         letI := t.bimoduleCategory
         CentralTranslationComparison M F) :
    MonoidallyIsomorphic (J) (F ⋙ K) := by
  let := t.rightAction
  let := t.bimoduleCategory
  let ev {P Q : B} (f : P ⟶ Q) (m : M) :
      P.unmop.obj.toFunctor.obj m ⟶ Q.unmop.obj.toFunctor.obj m :=
    f.unmop.hom.hom.app m
  have mult (X Y : Dᴹᵒᵖ) (m : M) : (αₗ X Y m).inv = ev (μ (R) X Y) m := by
    change 𝟙 _ ≫ 𝟙 _ ≫ ev (μ (R) X Y) m = _
    simp
  have comult (X Y : Dᴹᵒᵖ) (m : M) :
      (αₗ X Y m).hom = ev (Functor.OplaxMonoidal.δ (R) X Y) m := by
    change (ev (Functor.OplaxMonoidal.δ (R) X Y) m ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp
  let i (Z : Center C) : ((J).obj Z).1 ≅ (R).obj (F.obj Z).1 := by
    let P := ((J).obj Z).1.unmop.obj
    let Q := ((R).obj (F.obj Z).1).unmop.obj
    let e : P.toFunctor ≅ Q.toFunctor :=
      NatIso.ofComponents (h.iso Z) (fun f => h.naturality Z f)
    have u : IsModuleNatTrans C e.hom := fun X m =>
      (Iso.inv_comp_eq (centralActionIso Z X m)).mpr (h.left Z X m)
    exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := P) (G := Q) e u
      (IsModuleNatTrans.inv (C := C) e u))).mop
  have c (Z : Center C) (Y : Dᴹᵒᵖ) : (i Z).hom ▷ (R).obj Y ≫
      ((((K).obj (F.obj Z)).2.β ((R).obj Y)).hom) =
      (((J).obj Z).2.β ((R).obj Y)).hom ≫ (R).obj Y ◁ (i Z).hom := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    have cross : ev ((((K).obj (F.obj Z)).2.β ((R).obj Y)).hom) m =
        (centralActionIso (F.obj Z) Y m).hom := by
      rw [FusionCenter.mapEquivalence_crossing,centralActionIso,Iso.trans_hom,Iso.symm_hom,
        Iso.trans_hom,mult,comult]
      rfl
    have w := h.right Z Y m
    rw [← cross] at w
    exact w
  let j : (J) ≅ F ⋙ K := NatIso.ofComponents (fun Z =>
    Center.isoMk ⟨(i Z).hom,RelativeCenter.comm_of_image (R) (X := (J).obj Z)
      (Y := (K).obj (F.obj Z)) (i Z).hom (c Z)⟩) (by
      intro Z W g
      apply Center.ext
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      exact h.naturality_center g m)
  refine ⟨j,isMonoidal_of_tensor j.hom ?_⟩
  intro Z W
  rw [tensorHom_def']
  apply Center.ext
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  have a := h.tensor Z W m
  rw [mult] at a
  change _ = (_ ≫ _) ≫ (𝟙 _ ≫ _) ≫ _
  rw [Category.id_comp,Category.assoc]
  exact a

end CatLib.MoritaDualEquivalence
