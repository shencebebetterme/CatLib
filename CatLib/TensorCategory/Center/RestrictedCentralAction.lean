/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:37:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaRestrictAlong
public import CatLib.TensorCategory.Center.PositiveAction

/-! # Central actions under restriction of scalars -/

@[expose] public section
noncomputable section
namespace CatLib.CentralRestriction
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
open MonoidalOpposite Limits MonoidallyIsomorphic DualModuleCategory
universe u v
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
open RestrictAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction D M]
    [LinearModuleCategory D M k] (e : C ⥤ D) [e.Monoidal] [e.IsEquivalence]
    [e.Linear k] [e.Additive]
local notation "Zf" => mapEquivalence e
local notation "L" => centerAction D M k ⋙ Center.forget (DualModuleCategory D M k)
local notation "J" => centerAction C M k ⋙ Center.forget (DualModuleCategory C M k)
local notation "S" => reversedFunctor (restrictionExact e M M k)

omit [e.Linear k] [e.Additive] [LinearModuleCategory D M k] [Linear k M] [Abelian M] in
theorem crossing (Z : Center C) (X : C) (m : M) :
    letI := action e M
    (centralActionIso Z X m).hom =
      (centralActionIso ((Zf).obj Z) (e.obj X) m).hom := by
  let := action e M
  change ((αₗ (e.obj Z.1) (e.obj X) m).inv ≫ μ e Z.1 X ⊵ₗ m) ≫
    e.map (Z.2.β X).hom ⊵ₗ m ≫ δ e X Z.1 ⊵ₗ m ≫ (αₗ (e.obj X) (e.obj Z.1) m).hom = _
  simp only [centralActionIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
    mapEquivalence_crossing,Category.assoc]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

omit [e.Linear k] [e.Additive] in
theorem restricted :
    letI := action e M
    MonoidallyIsomorphic (J) ((Zf) ⋙ (L) ⋙ S) := by
  let := action e M
  let z (Z : Center C) : (J).obj Z ≅ ((L) ⋙ S).obj ((Zf).obj Z) := by
    let A := ((J).obj Z).unmop.obj
    let B := (((L) ⋙ S).obj ((Zf).obj Z)).unmop.obj
    let i : A.toFunctor ≅ B.toFunctor := Iso.refl _
    have u : IsModuleNatTrans C i.hom := by
      intro X m
      change (centralActionIso Z X m).inv ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫
        (centralActionIso ((Zf).obj Z) (e.obj X) m).inv
      rw [Category.comp_id,actionHomRight_id,Category.id_comp]
      exact congrArg Iso.inv (Iso.ext (crossing e Z X m))
    exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := A) (G := B) i u
      (IsModuleNatTrans.inv (C := C) i u))).mop
  let j : (J) ≅ (Zf) ⋙ (L) ⋙ S := NatIso.ofComponents z (by
    intro Z W f
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (Category.comp_id (e.map f.f ⊵ₗ m)).trans (Category.id_comp _).symm)
  refine ⟨j,isMonoidal_of_tensor j.hom ?_⟩
  intro Z W
  rw [tensorHom_def']
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change (𝟙 _ ≫ (αₗ (e.obj Z.1) (e.obj W.1) m).inv ≫ μ e Z.1 W.1 ⊵ₗ m) ≫ 𝟙 _ =
    (e.obj Z.1 ⊴ₗ 𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _ ≫ (αₗ (e.obj Z.1) (e.obj W.1) m).inv) ≫
      (𝟙 _ ≫ μ e Z.1 W.1) ⊵ₗ m
  simp


section Braided
variable [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.IsEquivalence]
    [F.Linear k] [F.Additive]
local notation "T" => reversedFunctor (restrictionExact F M M k)

theorem positive :
    letI := action F M
    letI := RestrictAction.linear (M := M) F k
    MonoidallyIsomorphic (positiveInduction k C M)
      (F ⋙ positiveInduction k D M ⋙ T) := by
  let := action F M
  let := RestrictAction.linear (M := M) F k
  have p := (restricted (k := k) (M := M) F).whiskerLeft (Center.ofBraided C)
  exact p.trans <| (assoc _ _ _).symm.trans <| ((map_positive F).whiskerRight _).trans <|
    (assoc _ _ _).trans <| (assoc (Center.ofBraided D) (L) (T)).symm.whiskerLeft _

theorem positive_equivalence (p : (positiveInduction k D M).IsEquivalence) :
    letI := action F M
    letI := RestrictAction.linear (M := M) F k
    (positiveInduction k C M).IsEquivalence := by
  let := action F M
  let := RestrictAction.linear (M := M) F k
  let := restrictionExact_isEquivalence F M M k
  let : (T).IsEquivalence :=
    inferInstanceAs (reversedEquivalence (restrictionExact F M M k).asEquivalence).functor.IsEquivalence
  obtain ⟨i,_⟩ := positive (M := M) (k := k) F
  exact Functor.isEquivalence_of_iso i.symm

end Braided
end CatLib.CentralRestriction
