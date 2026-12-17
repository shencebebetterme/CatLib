/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:49:23 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.CochainEnd

/-!
# Coefficients for the natural cochain end

Right duality moves the output parameter `Q` through the cochain end. In
particular a natural family `P ⊗ FX ⟶ Q ⊗ FX` is represented by a unique
arrow `P ⟶ Q ⊗ F(I(𝟙))`. This step allows iteration and partial averaging.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]

/-- Reassociate a parameter on the left of a family. -/
def tensorParameter (F : C ⥤ D) (T P : D) :
    F ⋙ tensorLeft (T ⊗ P) ≅ (F ⋙ tensorLeft P) ⋙ tensorLeft T :=
  NatIso.ofComponents (fun X => α_ T P (F.obj X)) fun f =>
    associator_naturality_right T P (F.map f)

omit [MonoidalCategory D] in
/-- Computing the mate of a natural transformation commutes with evaluation. -/
theorem mate_app {E : Type*} [Category* E] {L : D ⥤ E} {U : E ⥤ D} (a : L ⊣ U)
    (H : C ⥤ D) (J : C ⥤ E) (s : H ⋙ L ⟶ J) (X : C) :
    (((a.whiskerRight C).homEquiv H J) s).app X = a.homEquiv _ _ (s.app X) := by
  change ((a.whiskerRight C).unit.app H).app X ≫ U.map (s.app X) = _
  rw [Adjunction.whiskerRight_unit_app_app]
  rfl

/-- Tensoring a mate with an identity and evaluating the remaining factor. -/
theorem mate_tensor_eval {P Q Q' E X W : D} [ExactPairing Q Q']
    (g : P ⟶ Q ⊗ E) (u : E ⊗ X ⟶ W) :
    tensorLeftHomEquiv (P ⊗ X) Q Q' W
      ((α_ Q' P X).inv ≫ ((tensorLeftHomEquiv P Q Q' E).symm g) ▷ X ≫ u) =
    g ▷ X ≫ (α_ Q E X).hom ≫ Q ◁ u := by
  have h := tensorLeftHomEquiv_tensor (Y' := Q') g (𝟙 X)
  rw [tensorHom_id, tensorHom_id] at h
  rw [← Category.assoc, ← h, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc]

end

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- The underlying object of the relative end. -/
abbrev cochainEnd := (coinducedUnit k F).1

local notation "A" => cochainEnd k F

/-- Evaluation on `X` of a map into the cochain end with output coefficient `Q`. -/
def evaluateAt {P Q : D} (g : P ⟶ Q ⊗ A) (X : C) :
    P ⊗ F.obj X ⟶ Q ⊗ F.obj X :=
  g ▷ F.obj X ≫ (α_ Q A (F.obj X)).hom ≫ Q ◁ evaluate k F X

variable [Preadditive D] [Linear k D] [F.Additive] [F.Linear k]
    [∀ X Y : D, Module.Finite k (X ⟶ Y)]

/-- The cochain end represents natural transformations with parameters on both sides. -/
def coefficientEquiv (P Q : D) [HasRightDual Q] :
    (P ⟶ Q ⊗ A) ≃ (F ⋙ tensorLeft P ⟶ F ⋙ tensorLeft Q) :=
  (tensorLeftHomEquiv P Q (Qᘁ) A).symm.trans <|
    (cochainEndEquiv k F ((Qᘁ) ⊗ P)).trans <|
      ((tensorParameter F (Qᘁ) P).homCongr (Iso.refl _)).trans
        (((tensorLeftAdjunction Q (Qᘁ)).whiskerRight C).homEquiv _ _)

theorem coefficientEquiv_app {P Q : D} [HasRightDual Q] (g : P ⟶ Q ⊗ A) (X : C) :
    (coefficientEquiv k F P Q g).app X = evaluateAt k F g X := by
  simp only [coefficientEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  erw [mate_app, tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rw [NatTrans.comp_app, cochainEndEquiv_app]
  exact mate_tensor_eval g (evaluate k F X)

/-- Joint faithfulness of evaluation on the objects of the source. -/
theorem evaluateAt_ext {P Q : D} [HasRightDual Q] {g h : P ⟶ Q ⊗ A}
    (he : ∀ X, evaluateAt k F g X = evaluateAt k F h X) : g = h := by
  apply (coefficientEquiv k F P Q).injective
  ext X
  rw [coefficientEquiv_app, coefficientEquiv_app, he]

end CatLib.DavydovYetter
