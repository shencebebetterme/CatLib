/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:49:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Operations
public import CatLib.TensorCategory.Module.FrobeniusRegular
public import CatLib.CategoryTheory.LinearAdjunction

/-! # The Frobenius form on the algebra induced by a tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Reynolds
open CategoryTheory MonoidalCategory Category MonObj TensorFunctor Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {B D : Type*} [Category* B] [Category* D] [MonoidalCategory B] [MonoidalCategory D]
    {F : B ⥤ D} [F.Monoidal] {I : D ⥤ B} (a : F ⊣ I)
local notation "A" => Mon.X (inducedUnitAlgebra a)

def rightAction (L : D) : I.obj L ⊗ A ⟶ I.obj L :=
  letI := a.rightAdjointLaxMonoidal
  Functor.LaxMonoidal.μ I L (𝟙_ D) ≫ I.map (ρ_ L).hom

theorem action_unit : rightAction a (𝟙_ D) = μ[A] := by
  let e := a.counit.app (𝟙_ D)
  let g := Functor.OplaxMonoidal.δ F A A ≫ (e ⊗ₘ e)
  apply (a.homEquiv _ _).symm.injective
  change (a.homEquiv _ _).symm (a.homEquiv _ _ g ≫ I.map (ρ_ (𝟙_ D)).hom) =
    F.map μ[A] ≫ e
  rw [← a.homEquiv_naturality_right,Equiv.symm_apply_apply]
  apply (cancel_epi (Functor.LaxMonoidal.μ F A A)).mp
  unfold g
  rw [assoc,Functor.Monoidal.μ_δ_assoc]
  erw [inducedUnit_mul_counit a]
  unfold e
  monoidal

@[reassoc] theorem action_natural {L : D} (f : L ⟶ 𝟙_ D) :
    I.map f ▷ A ≫ μ[A] = rightAction a L ≫ I.map f := by
  let := a.rightAdjointLaxMonoidal
  rw [← action_unit]
  change I.map f ▷ I.obj (𝟙_ D) ≫ Functor.LaxMonoidal.μ I _ _ ≫ I.map (ρ_ _).hom =
    (Functor.LaxMonoidal.μ I _ _ ≫ I.map (ρ_ _).hom) ≫ I.map f
  rw [Functor.LaxMonoidal.μ_natural_left_assoc,assoc,← I.map_comp,← I.map_comp,
    rightUnitor_naturality]

theorem adjoint_element (z : 𝟙_ D ⟶ 𝟙_ D) :
    a.homEquiv _ _ (Functor.OplaxMonoidal.η F ≫ z) = η[A] ≫ I.map z := by
  rw [a.homEquiv_naturality_right]
  congr 1
  apply (a.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply,Adjunction.homEquiv_counit]
  apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
  rw [Functor.Monoidal.ε_η,induced_unit]

section
variable (k : Type*) [Field k] [Preadditive B] [Preadditive D] [Linear k B] [Linear k D]
    [MonoidalPreadditive B] [MonoidalLinear k B] [F.Additive] [F.Linear k]

def elements : (𝟙_ D ⟶ 𝟙_ D) ≃ₗ[k] (𝟙_ B ⟶ A) :=
  (Linear.homCongr k (Functor.Monoidal.εIso F) (Iso.refl _)).trans
    (LinearAdjunction.homEquiv k a _ _).symm

omit [MonoidalPreadditive B] [MonoidalLinear k B] in
theorem multiply (z : 𝟙_ D ⟶ 𝟙_ D) :
    elements a k z ▷ A ≫ μ[A] = (λ_ A).hom ≫ I.map z := by
  have e : elements a k z = η[A] ≫ I.map z := by
    change a.homEquiv _ _ ((Functor.OplaxMonoidal.η F ≫ z) ≫ 𝟙 _) = _
    rw [comp_id,adjoint_element]
  rw [e,comp_whiskerRight,assoc,action_natural,action_unit,MonObj.one_mul_assoc]

variable (b : ExactPairing (inducedUnitAlgebra a).X (inducedUnitAlgebra a).X)
    (t : (inducedUnitAlgebra a).X ⟶ 𝟙_ B)
    (ht : @ExactPairing.evaluation _ _ _ _ _ b = μ[(inducedUnitAlgebra a).X] ≫ t)

def form : (𝟙_ D ⟶ 𝟙_ D) ≃ₗ[k] (A ⟶ 𝟙_ B) :=
  letI := b
  (elements a k).trans <|
    (Linear.homCongr k (Iso.refl _) (λ_ A).symm).trans <|
    (tensorRightHomLinearEquiv k (𝟙_ B) A A (𝟙_ B)).symm.trans
      (Linear.homCongr k (λ_ A) (Iso.refl _))

include ht in
theorem form_apply (z : 𝟙_ D ⟶ 𝟙_ D) : form a k b z = I.map z ≫ t := by
  let := b
  let g := elements a k z
  have e : g ▷ A ≫ ε_ A A = (λ_ A).hom ≫ I.map z ≫ t := by
    rw [ht,← assoc,multiply,assoc]
  change ((λ_ A).inv ≫ (tensorRightHomEquiv (𝟙_ B) A A (𝟙_ B)).symm
    ((𝟙 _ ≫ g) ≫ (λ_ A).inv)) ≫ 𝟙 _ = _
  rw [comp_id,id_comp]
  suffices (tensorRightHomEquiv (𝟙_ B) A A (𝟙_ B)).symm (g ≫ (λ_ A).inv) =
      g ▷ A ≫ ε_ A A by rw [this,e,Iso.inv_hom_id_assoc]
  dsimp [tensorRightHomEquiv]
  monoidal

include ht in
omit [MonoidalLinear k B] [F.Additive] [F.Linear k] [Linear k B] [Linear k D] in
theorem detects [I.Faithful] [I.PreservesZeroMorphisms] {L : D} (f : L ⟶ 𝟙_ D) :
    I.map f ≫ t = 0 ↔ f = 0 := by
  let := b
  let : HasRightDual (A) := {rightDual := A, exact := b}
  refine ⟨fun e => ?_,fun h => by rw [h,I.map_zero,zero_comp]⟩
  have w : I.map f ▷ A ≫ ε_ A A = 0 := by
    rw [ht,action_natural_assoc,e,comp_zero]
  apply I.map_injective
  rw [I.map_zero]
  apply (cancel_mono (λ_ A).inv).mp
  rw [zero_comp]
  have p := congrArg (tensorRightHomEquiv (I.obj L) A A (𝟙_ B)) w
  have eq : tensorRightHomEquiv (I.obj L) A A (𝟙_ B) (I.map f ▷ A ≫ ε_ A A) =
      I.map f ≫ (λ_ A).inv :=
    @tensorRightHomEquiv_whiskerRight_comp_evaluation B _ _ A (I.obj L) _ (I.map f)
  rw [eq] at p
  refine p.trans ?_
  dsimp [tensorRightHomEquiv]
  simp

include ht in
theorem annihilator [I.Faithful] [I.PreservesZeroMorphisms] {L : D} (i : L ⟶ 𝟙_ D)
    (z : 𝟙_ D ⟶ 𝟙_ D) :
    I.map i ≫ form a k b z = 0 ↔ i ≫ z = 0 := by
  rw [form_apply a k b t ht,← assoc,← I.map_comp,detects a b t ht]

end
end CatLib.ActionEnd.Reynolds
