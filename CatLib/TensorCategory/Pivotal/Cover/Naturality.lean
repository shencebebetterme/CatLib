/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:24:19 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Indicator

/-! # Naturality of rotation in the pivotal object -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

/-- Apply the same isomorphism to every letter. -/
def strands {X Y : C} (e : X ≅ Y) : ∀ n, tensorPowerObject X n ≅ tensorPowerObject Y n
  | 0 => Iso.refl _
  | n+1 => e ⊗ᵢ strands e n

omit [RightRigidCategory C] in
theorem append_natural {X Y : C} (e : X ≅ Y) (n : ℕ) :
    ((strands e n).hom ⊗ₘ e.hom) ≫ (append Y n).hom =
      (append X n).hom ≫ (strands e (n+1)).hom := by
  induction n with
  | zero => simp [append,strands,tensorPowerObject]
  | succ n ih =>
    change ((e.hom ⊗ₘ _) ⊗ₘ _) ≫ (α_ _ _ _).hom ≫ Y ◁ (append Y n).hom =
      ((α_ _ _ _).hom ≫ X ◁ (append X n).hom) ≫ (e.hom ⊗ₘ (strands e (n+1)).hom)
    rw [associator_naturality_assoc,assoc,tensorHom_comp_whiskerLeft,
      whiskerLeft_comp_tensorHom,ih]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

theorem rotate_first {V W : PivotalPair C} (h : V ⟶ W) {Y : C} (f : 𝟙_ C ⟶ V.obj ⊗ Y) :
    rotate k W Y (f ≫ h.1 ▷ Y) = rotate k V Y f ≫ Y ◁ h.1 := by
  obtain ⟨g,rfl⟩ := exists_cup f
  have e : (h.1ᘁ)ᘁ ≫ W.lift.inv = V.lift.inv ≫ h.1 := by
    apply (cancel_epi V.lift.hom).mp
    rw [Iso.hom_inv_id_assoc,← assoc,← show h.1 ≫ W.lift.hom =
      V.lift.hom ≫ (h.1ᘁ)ᘁ from h.2,assoc,Iso.hom_inv_id,comp_id]
  rw [assoc,whisker_exchange,← assoc,← coevaluation_comp_rightAdjointMate,assoc,
    ← whiskerLeft_comp,rotate_cup,rotate_cup,comp_whiskerRight]
  simp only [assoc]
  rw [whisker_exchange_assoc,← assoc,← coevaluation_comp_rightAdjointMate,assoc,
    ← whiskerLeft_comp_assoc,e,whiskerLeft_comp,assoc,whisker_exchange]

theorem step_iso {V W : PivotalPair C} (e : V.obj ≅ W.obj)
    (h : e.hom ≫ W.lift.hom = V.lift.hom ≫ (doubleDual C).map e.hom)
    (n : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject V.obj (n+1)) :
    step k W n (f ≫ (strands e (n+1)).hom) =
      step k V n f ≫ (strands e (n+1)).hom := by
  rw [step_apply,step_apply,assoc,← append_natural]
  change rotate k W _ (f ≫ (e.hom ⊗ₘ (strands e n).hom)) ≫ _ = _
  rw [MonoidalCategory.tensorHom_def,← assoc,rotate_natural,
    rotate_first k (show V ⟶ W from ⟨e.hom,h⟩),assoc,assoc,tensorHom_def',assoc]

theorem positive_iso {V W : PivotalPair C} (e : V ≅ W) (n : ℕ) (r : ℤ) :
    positive k V n r = positive k W n r := by
  let i : V.obj ≅ W.obj := (forget C).mapIso e
  apply trace_winding (Linear.homCongr k (Iso.refl _) (strands i (n+1)))
    (step k V n) (step k W n)
  intro f
  change step k W n ((𝟙 _ ≫ f) ≫ _) = (𝟙 _ ≫ _) ≫ _
  rw [id_comp,id_comp]
  exact step_iso k i e.hom.2 n f


end CatLib.FusionCenter.PivotalPair
