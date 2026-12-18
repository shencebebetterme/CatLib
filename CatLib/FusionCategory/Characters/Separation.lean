/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:58:17 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Ring
public import CatLib.FusionCategory.Characters.Cointegral

/-! # Detection of the radical by class functions -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

open MonObj
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

local notation "M" => Center.Hom.f (μ[Mon.X (TensorFunctor.inducedUnitAlgebra a)])
local notation "A" => Sigma.fst (I.obj (𝟙_ C))

/-- Associativity of the canonical action. -/
theorem adjointAction_mul (X : C) :
    M ▷ X ≫ adjointAction k a X = (α_ A A X).hom ≫
      A ◁ adjointAction k a X ≫ adjointAction k a X := by
  let Z := I.obj (𝟙_ C)
  let e : Z.1 ⟶ 𝟙_ C := a.counit.app _
  let m := μ[(TensorFunctor.inducedUnitAlgebra a).X]
  have h : m.f ▷ X ≫ (Z.2.β X).hom = ((Z ⊗ Z).2.β X).hom ≫ X ◁ m.f := m.comm X
  unfold adjointAction
  erw [← assoc, h, assoc, ← whiskerLeft_comp_assoc, inducedUnit_mul_counit]
  simp only [Center.tensor_β, Center.tensor_fst, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom, tensorHom_def']
  calc
    _ = (α_ Z.1 Z.1 X).hom ⊗≫ Z.1 ◁ (Z.2.β X).hom ⊗≫
        ((Z.2.β X).hom ▷ Z.1 ≫ (X ⊗ Z.1) ◁ e) ⊗≫ X ◁ e ⊗≫ (ρ_ X).hom := by
      dsimp only [Z,e]
      monoidal
    _ = _ := by rw [← whisker_exchange]; dsimp only [Z,e]; monoidal

/-- A generalized element acting trivially on X annihilates its character
even after multiplication by the variable of the adjoint algebra. -/
theorem character_mul_zero {T : C} (f : T ⟶ (I.obj (𝟙_ C)).1) (X : C)
    (h : f ▷ X ≫ adjointAction k a X = 0) (p : PivotalStructure C) :
    (f ▷ A ≫ M) ≫ internalCharacter k a p X = 0 := by
  rw [character_comp, comp_whiskerRight, assoc, adjointAction_mul, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, h, comp_zero, comp_zero]
  simp [tensorRightHomEquiv]

open scoped TensorProduct
variable (p : PivotalStructure C)

theorem separates_of_surjective (surj : Function.Surjective (classFunctionMap k a p))
    (l : (I.obj (𝟙_ C)).1 ⟶ 𝟙_ C) (hl : PerfectEvaluation (M ≫ l))
    {T : C} (f : T ⟶ (I.obj (𝟙_ C)).1)
    (hf : ∀ i : SimpleClass C, f ▷ i.rep ≫ adjointAction k a i.rep = 0) :
    f = 0 := by
  let b := (GrothendieckRing.compositionBasis (C := C) k).baseChange k
  let w := (Linear.leftComp k (𝟙_ C) (f ▷ A ≫ M)).comp (classFunctionMap k a p)
  have hw : w = 0 := by
    apply b.ext
    intro i
    change (f ▷ A ≫ M) ≫ classFunctionMap k a p (b i) = 0
    rw [classFunctionMap_basis]
    exact character_mul_zero k a f i.rep (hf i) p
  obtain ⟨x,rfl⟩ := surj l
  apply (hl T).injective
  change f ▷ A ≫ _ ≫ _ = (0 : T ⟶ A) ▷ A ≫ _
  rw [← assoc]
  change w x = _
  rw [hw]
  simp

end CatLib.FusionCenter
