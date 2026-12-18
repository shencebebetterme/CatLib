/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:23:33 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.LeftAdjoint

/-! # The right adjoint from the left adjoint by rigidity -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace TensorFunctor
open RelativeCenter Category Functor.Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [RigidCategory C] [RightRigidCategory D] {F : C ⥤ D} [F.Monoidal] {L : D ⥤ C} (a : L ⊣ F)

def dualHom (Y : D) (X : C) :
    (X ⟶ ᘁ(L.obj (Yᘁ))) ≃ (F.obj X ⟶ Y) :=
  (Iso.homCongr (Iso.refl _) (ρ_ _).symm).trans <|
    (tensorLeftHomEquiv _ _ (L.obj (Yᘁ)) _).symm.trans <|
      (tensorHomEquiv a _ X (𝟙_ C)).trans <|
        (Iso.homCongr (Iso.refl _) (εIso F).symm).trans <|
          (tensorLeftHomEquiv _ Y (Yᘁ) _).trans <|
            Iso.homCongr (Iso.refl _) (ρ_ Y)

theorem dualHom_naturality (Y : D) {X Z : C} (f : X ⟶ Z) (g : Z ⟶ ᘁ(L.obj (Yᘁ))) :
    dualHom a Y X (f ≫ g) = F.map f ≫ dualHom a Y Z g := by
  simp only [dualHom,Equiv.trans_apply,Iso.homCongr_apply,Iso.refl_inv,Iso.symm_hom,
    id_comp,assoc,tensorLeftHomEquiv_symm_naturality,tensorHomEquiv_apply,Functor.map_comp]
  rw [← assoc (F.map f)]
  congr 1
  apply (tensorLeftHomEquiv _ Y (Yᘁ) _).symm.injective
  rw [Equiv.symm_apply_apply,tensorLeftHomEquiv_symm_naturality,Equiv.symm_apply_apply]
  erw [← Functor.LaxMonoidal.μ_natural_right_assoc, ← whisker_exchange_assoc (a.unit.app (Yᘁ)) (F.map f)]
  rfl

/-- The formula is R(Y) = ᘁL(Yᘁ). -/
def rightFromLeft : Σ R, F ⊣ R :=
  let E := fun (X : C) (Y : D) => (dualHom a Y X).symm
  let n := fun (X Z : C) (Y : D) (f : X ⟶ Z) (g : F.obj Z ⟶ Y) => by
    show E X Y (F.map f ≫ g) = f ≫ E Z Y g
    apply (dualHom a Y X).injective
    rw [dualHom_naturality]
    simp [E]
  ⟨Adjunction.rightAdjointOfEquiv E n,Adjunction.adjunctionOfEquivRight E n⟩

end TensorFunctor

namespace TensorExactSequence
variable (k : Type*) [Field k] {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)

include s in
theorem hasRightAdjoint : F.IsLeftAdjoint := by
  let := s.hasLeftAdjoint k
  exact (TensorFunctor.rightFromLeft (Adjunction.ofIsRightAdjoint F)).2.isLeftAdjoint

end TensorExactSequence
end CatLib
