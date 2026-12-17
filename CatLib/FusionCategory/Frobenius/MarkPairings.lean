/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:16:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkPivotalSum
public import CatLib.FusionCategory.Frobenius.DelignePivot

/-! # Changing the dual representative in a pivotal lift -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ D] [FusionCategory ℂ E]
    {q : PivotalStructure D} {w : AbsoluteValue ℂ ℝ≥0}
open MonoidalPreadditive FusionTree
variable {I : Type} {L : I → E}
namespace SourceMark
variable {F : D ⥤ E} [F.Monoidal] {X Y : E} (n : SourceNorm q w)
    (p : PivotalStructure E)

theorem cap_pairing (P : Pairings X) (hp : p.iso.hom.app X = P.liftIso.hom) :
    pivotalCap p X = X ◁ P.firstIso.hom ≫ P.backward.evaluation' := by
  rw [pivotalCap,hp]
  change (P.secondIso.hom ≫ P.firstIso.homᘁ) ▷ (Xᘁ : E) ≫ _ = _
  rw [comp_whiskerRight,Category.assoc,rightAdjointMate_comp_evaluation,← whisker_exchange_assoc]
  exact congrArg (_ ≫ ·) (rightDualIso_evaluation P.backward (RightRigidCategory.rightDual _).exact)

def along (y : SourceMark F Y) (v : Y ≅ X) : SourceMark F X :=
  ⟨y.src,y.iso ≪≫ v⟩

omit [FusionCategory ℂ E] [F.Monoidal] in
theorem along_hom (y : SourceMark F Y) (v : Y ≅ X) : Good n y (y.along v) v.hom :=
  ⟨𝟙 _,n.id_le _,by rw [F.map_id,Category.id_comp]; rfl⟩

omit [FusionCategory ℂ E] [F.Monoidal] in
theorem along_inv (y : SourceMark F Y) (v : Y ≅ X) : Good n (y.along v) y v.inv :=
  ⟨𝟙 _,n.id_le _,by simp [along]⟩

theorem dual_of_pairing (x : SourceMark F X) (P : Pairings X) (y : SourceMark F P.dual)
    (hp : p.iso.hom.app X = P.liftIso.hom)
    (hc : Good n (one F) (x.tensor y) P.forward.coevaluation')
    (he : Good n (y.tensor x) (one F) P.forward.evaluation')
    (hb : Good n (x.tensor y) (one F) P.backward.evaluation') :
    ∃ z, DualMaps n p x z := by
  let z := y.along P.firstIso.symm
  have h₁ : Good n y z P.firstIso.inv := along_hom n y _
  have h₂ : Good n z y P.firstIso.hom := along_inv n y _
  refine ⟨z,?_,?_,?_⟩
  · have eq : η_ X (Xᘁ) ≫ X ◁ P.firstIso.hom = P.forward.coevaluation' :=
      rightDualIso_coevaluation (RightRigidCategory.rightDual _).exact P.forward
    have h := hc.thenGood (h₁.left x)
    rwa [← eq,Category.assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,Category.comp_id] at h
  · have eq : P.firstIso.hom ▷ X ≫ P.forward.evaluation' = ε_ X (Xᘁ) :=
      rightDualIso_evaluation (RightRigidCategory.rightDual _).exact P.forward
    rw [← eq]
    exact (h₂.right x).thenGood he
  · rw [cap_pairing p P hp]
    exact (h₂.left x).thenGood hb

end SourceMark
end CatLib.Frobenius
