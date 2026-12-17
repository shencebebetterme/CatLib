/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:10:58 +08:00
-/
module

public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.TensorCategory.Crossed.TannakianRecovery
public import CatLib.TensorCategory.Crossed.Nondegenerate

/-! # Faithful grading of a nondegenerate de-equivariantization

Use the actual twisted-local grading of the free-module construction.
Braided recovery transports nondegeneracy to its gauging. The gauging
criterion then forces every degree to occur, without a restriction on
the order of the group.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u

/-- An additive braided equivalence transports triviality of the Müger center. -/
theorem IsMugerNondegenerate.of_equivalence {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.IsEquivalence] (nd : IsMugerNondegenerate C) :
    IsMugerNondegenerate D := by
  funext Y
  let X := F.objPreimage Y
  let e : F.obj X ≅ Y := F.objObjPreimageIso Y
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · have cx : braidedCentralizer (⊤ : ObjectProperty C) X := fun Z _ =>
      (centralizes_map_iff F X Z).mp (((h (F.obj Z) trivial).symm.of_mono_right e.hom).symm)
    rw [nd] at cx
    obtain ⟨n,⟨a⟩⟩ := cx.map F
    exact ⟨n,⟨e.symm ≪≫ a⟩⟩
  · have units : IsSumOfTensorUnits X := by
      obtain ⟨n,⟨a⟩⟩ := h
      exact (isSumOfTensorUnits_map_iff F (Functor.FullyFaithful.ofFullyFaithful F) X).mp
        ⟨n,⟨e ≪≫ a⟩⟩
    rw [← nd] at units
    intro W _
    let Z := F.objPreimage W
    let i : F.obj Z ≅ W := F.objObjPreimageIso W
    have c := (centralizes_map_iff F X Z).mpr (units Z trivial)
    exact ((c.of_mono_right i.inv).symm.of_mono_right e.inv).symm

namespace Deequivariantization
open RightModules FiniteGroupRepresentations GaloisAlgebra
set_option maxHeartbeats 1200000
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

local notation "A" => algebra F
local notation "D" => Modules F
local notation "ρ" => mapAction F (functionAlgebra k G) (rightTranslation k G)

/-- EGNO 9.13.2. The homogeneous objects are exactly the twisted-local
modules for the right translation action. -/
theorem exists_faithful_grading (nd : IsMugerNondegenerate C) :
    let et := functionAlgebra_connectedEtale F
    letI := et.1.1
    letI := fusion k (A).X et
    letI := SimpleClass.fintype k D
    letI : RigidCategory D := (fusion k (A).X et).rigid
    ∃ γ : FusionGrading k (Modules F) G, γ.IsFaithful ∧
      ∀ g M, γ.component k (Modules F) g M ↔ IsTwistedLocal A ρ g M := by
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := fusion k (A).X et
  let := SimpleClass.fintype k D
  let : CentralMonObj (A).X := braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let := action F
  let : RigidCategory D := (fusion k (A).X et).rigid
  let : TensorGroupAction k G D := GaloisAlgebra.tensorAction k A ρ
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful F⟩
  obtain ⟨γ,b,c,_,⟨br⟩⟩ := exists_crossed_recovery F
  refine ⟨γ,?_,c⟩
  let := b.gauging
  let := b.gaugedFusion
  let e := recovery F
  let : e.functor.Braided := br
  let : e.functor.Additive := ⟨by
    intro X Y f g
    exact EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext (by
      change (f + g) ▷ (A).X = f ▷ (A).X + g ▷ (A).X
      simp))⟩
  exact (b.gauging_nondegenerate_iff.mp (nd.of_equivalence e.functor)).1

end Deequivariantization
end CatLib