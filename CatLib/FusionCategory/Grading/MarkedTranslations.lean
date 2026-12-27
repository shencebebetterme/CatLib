/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:30:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TranslationDescent
public import CatLib.FusionCategory.Grading.NeutralAction

/-! # Translations of a marked neutral category

A braided equivalence to the neutral component transports actual
translations to a lift on the marking category. The comparison to
the original tensor action is part of the construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {k G D C : Type*} [Field k] [Group G]
    [Category* D] [FusionCategory k D] [CategoricalGroupAction G D] [TensorGroupAction k G D]
    [Category* C] [BraidedFusionCategory k C]

namespace MarkedTranslations
variable {H : Type*} [Category* H] [BraidedFusionCategory k H]
    {F : H ⥤ D} [F.Monoidal] (b : MarkedTranslations (k := k) G F)
    (e : LinearBraidedEquivalence k C H)
local notation "W" => e.equiv.functor
local notation "V" => e.equiv.inverse

/-- Change the marking by any braided equivalence. -/
def along : MarkedTranslations (k := k) G ((W) ⋙ F) where
  translation g := (e.trans (b.translation g)).trans e.symm
  iso g :=
    Functor.associator (W) F (act D g) ≪≫
      Functor.isoWhiskerLeft (W) (b.iso g) ≪≫
      (Functor.associator (W) (b.action g) F).symm ≪≫
      Functor.isoWhiskerLeft ((W) ⋙ b.action g) (e.equiv.invFunIdAssoc F).symm ≪≫
      (Functor.associator ((W) ⋙ b.action g) (V) ((W) ⋙ F)).symm
  monoidal g := by
    let := e.equiv.inverseMonoidal
    have t : (e.equiv.invFunIdAssoc F).hom.IsMonoidal :=
      inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator (V) (W) F).inv ≫
        Functor.whiskerRight e.equiv.counitIso.hom F ≫ F.leftUnitor.hom))
    exact inferInstanceAs ((Functor.associator (W) F (act D g)).hom ≫
      Functor.whiskerLeft (W) (b.iso g).hom ≫
      (Functor.associator (W) (b.action g) F).inv ≫
      Functor.whiskerLeft ((W) ⋙ b.action g) (e.equiv.invFunIdAssoc F).inv ≫
      (Functor.associator ((W) ⋙ b.action g) (V) ((W) ⋙ F)).inv).IsMonoidal

variable [F.Full] [F.Faithful] {L : Discrete G ⥤ BraidedAut k H} [L.Monoidal]

/-- No other isomorphism class of action admits a comparison along the given marking. -/
theorem comparison_iff :
    Nonempty (LiftComparison F L) ↔ MonoidallyIsomorphic b.lift.braidedFunctor L :=
  (b.liftComparison.changeEquiv (R := L)).symm.nonempty_congr.trans
    ⟨fun ⟨⟨i,h⟩⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨⟨i,h⟩⟩⟩

end MarkedTranslations

variable [IsAlgClosed k] [Finite G] [Fintype (SimpleClass D)]
    {γ : FusionGrading k D G} (B : CrossedBraiding γ)
attribute [local instance] FusionGrading.neutralFusionCategory
local notation "P" => γ.component k D 1

/-- The neutral translations have the same tensor structure as the ambient action. -/
def neutralTranslations :
    letI := B.neutralBraided
    letI := BraidedFusionCategory.ofExisting k (γ.Component 1)
    MarkedTranslations (k := k) G (P).ι := by
  let := B.neutralBraided
  let := BraidedFusionCategory.ofExisting k (γ.Component 1)
  refine { translation := B.neutralAction, iso := fun _ => Iso.refl _, monoidal := ?_ }
  intro g
  apply isMonoidal_of_tensor
  intro X Y
  change (Functor.LaxMonoidal.μ (act D g) X.obj Y.obj ≫ (act D g).map (𝟙 _)) ≫ 𝟙 _ =
    (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫
      Functor.LaxMonoidal.μ (act D g) X.obj Y.obj ≫ (act D g).map (𝟙 _)
  rw [Category.comp_id,id_tensorHom_id,Category.id_comp,Category.id_comp]

/-- The marked translations of an arbitrary crossed neutral equivalence. -/
def markedTranslations
    (e : letI := B.neutralBraided; LinearBraidedEquivalence k C (γ.Component 1)) :
    letI := B.neutralBraided
    MarkedTranslations (k := k) G (e.equiv.functor ⋙ (P).ι) := by
  let := B.neutralBraided
  let := BraidedFusionCategory.ofExisting k (γ.Component 1)
  exact B.neutralTranslations.along e

end CatLib.CrossedBraiding
