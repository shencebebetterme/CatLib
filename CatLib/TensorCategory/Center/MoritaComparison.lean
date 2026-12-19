/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:18:58 +08:00
-/
module

public import CatLib.TensorCategory.Center.MoritaTransport
public import CatLib.TensorCategory.Module.BimoduleCategory
public import CatLib.TensorCategory.Module.CentralTranslationComparison

/-! # Translating central objects along a finite Morita comparison -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
variable {k : Type*} [Field k] {C D M : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [Category* M] [Abelian M]
    [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (t : MoritaDualEquivalence (C := C) (D := D) k M)
    {F : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal]
local instance exactLeft (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local notation "J" => DualModuleCategory.centerAction C M k
set_option quotPrecheck false
local notation "R" => t.equiv.functor
local notation "K" => FusionCenter.mapEquivalence (R)
local notation "B" => DualModuleCategory C M k
set_option backward.isDefEq.respectTransparency false

/-- Each central object acts on the left as its image acts on the right.
The two lineators and the tensor comparison come from the monoidal
natural transformation between the corresponding center functors. -/
theorem translation_of_comparison (h : MonoidallyIsomorphic (J) (F ⋙ K)) :
    letI := t.rightAction
    letI := t.bimoduleCategory
    Nonempty (CentralTranslationComparison M F) := by
  let := t.rightAction
  let := t.bimoduleCategory
  obtain ⟨i,hi⟩ := h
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
  let ec (m : M) {P Q : Center B} (f : P ⟶ Q) := ev f.f m
  let a (Z : Center C) (m : M) : Z.1 ⊙ₗ m ≅ (F.obj Z).1 ⊙ₗ m :=
    { hom := ev (i.hom.app Z).f m
      inv := ev (i.inv.app Z).f m
      hom_inv_id := congrArg (ec m) (i.hom_inv_id_app Z)
      inv_hom_id := congrArg (ec m) (i.inv_hom_id_app Z) }
  refine ⟨{ iso := a
            naturality := fun Z _ _ f => (i.hom.app Z).f.unmop.hom.hom.naturality f
            naturality_center := fun f m => congrArg (ec m) (i.hom.naturality f)
            left := ?_
            right := ?_
            tensor := ?_ }⟩
  · intro Z X m
    exact (Iso.inv_comp_eq (centralActionIso Z X m)).mp ((i.hom.app Z).f.unmop.hom.comm X m)
  · intro Z Y m
    have cross : ev ((((K).obj (F.obj Z)).2.β ((R).obj Y)).hom) m =
        (centralActionIso (F.obj Z) Y m).hom := by
      rw [FusionCenter.mapEquivalence_crossing,centralActionIso,Iso.trans_hom,Iso.symm_hom,
        Iso.trans_hom,mult,comult]
      rfl
    rw [← cross]
    exact congrArg (fun f => ev f m) ((i.hom.app Z).comm ((R).obj Y))
  intro Z W m
  have q := hi.tensor Z W
  rw [tensorHom_def'] at q
  refine (congrArg (ec m) q).trans ?_
  change (_ ≫ _) ≫ (𝟙 _ ≫ _) ≫ _ = _
  rw [Category.id_comp,Category.assoc,mult]
  rfl

end CatLib.MoritaDualEquivalence
