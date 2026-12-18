/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:24:54 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Sweedler
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Scaling the categorical Sweedler powers -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)
variable [IsAlgClosed k] {D : C} (d : IsTensorInvertible D)
  {t : 𝟙_ C ⟶ (I.obj D).1} (h : LeftInvariant (leftAction a D) (a.counit.app (𝟙_ C)) t)

variable {t' : 𝟙_ C ⟶ (I.obj D).1} (h' : LeftInvariant (leftAction a D) (a.counit.app (𝟙_ C)) t')
  (r : k) (eq : r • t = t')

omit [IsAlgClosed k] in
include eq in
theorem scale_projection (X : C) :
    ∃ f : integrated k a t' X ⟶ integrated k a t X,
      f ≫ inclusion k a t X = inclusion k a t' X ∧
      projection k a t' X ≫ f ▷ D = r • projection k a t X := by
  have ht : r • (transform k a t).app X = (transform k a t').app X := by
    rw [← eq, ← transformEquiv_apply, ← transformEquiv_apply, map_smul]
    rfl
  have w : (r • 𝟙 (X ⊗ (ᘁD : C))) ≫ contraction k a t X =
      contraction k a t' X ≫ 𝟙 X := by
    rw [Linear.smul_comp,id_comp,comp_id]
    change r • (tensorRightHomLinearEquiv k X (ᘁD) D X).symm ((transform k a t).app X) =
      (tensorRightHomLinearEquiv k X (ᘁD) D X).symm ((transform k a t').app X)
    rw [← map_smul,ht]
  let f := image.map (Arrow.homMk' _ _ w)
  have hf : f ≫ inclusion k a t X = inclusion k a t' X :=
    (image.map_homMk'_ι w).trans (comp_id _)
  refine ⟨f,hf,?_⟩
  have := inclusion_mono k a t X
  apply (cancel_mono (inclusion k a t X ▷ D)).mp
  rw [assoc, ← comp_whiskerRight, hf, projection_inclusion, Linear.smul_comp,
    projection_inclusion, ht]

include eq in
theorem scale_interchange (X Y : C) :
    interchange k a d h' X Y = r • interchange k a d h X Y := by
  obtain ⟨f,hf,hq⟩ := scale_projection k a r eq X
  unfold interchange
  rw [← hf, comp_whiskerRight, comp_whiskerRight]
  rw [← comp_whiskerRight_assoc, ← swap_left (s := integration_trivial k a t h d X),
    comp_whiskerRight, assoc, ← associator_inv_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, hq, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

include eq in
theorem scale_sweedler (n : ℕ) :
    sweedlerPower k a d h' n = r • sweedlerPower k a d h n := by
  unfold sweedlerPower
  rw [← map_smul]
  congr 1
  ext X
  change _ = r • (sweedlerTransform k a d h n).app X
  simp only [sweedlerTransform, contract, scale_interchange k a d h h' r eq,
    Linear.smul_comp, Linear.comp_smul]

end CatLib.FusionCenter.Integrals
