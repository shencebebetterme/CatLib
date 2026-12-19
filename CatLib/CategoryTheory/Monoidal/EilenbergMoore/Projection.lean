/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:48:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Exact

/-! # Projection maps for Eilenberg–Moore algebras -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- The projection conditions on the two free objects. -/
class InvertibleStrength (T : Monad C) [IsMonoidalMonad T] : Prop where
  left (X Y : C) : IsIso ((T.η.app X ▷ T.obj Y) ≫ μ T.toFunctor X Y)
  right (X Y : C) : IsIso ((T.obj X ◁ T.η.app Y) ≫ μ T.toFunctor X Y)

variable [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
attribute [local instance] has preserves

variable (T) (X Y : C)

def freeIso : prod (T.free.obj X) (T.free.obj Y) ≅ T.free.obj (X ⊗ Y) where
  hom := desc (free_bilin T X Y)
  inv := extend _ ((T.η.app X ⊗ₘ T.η.app Y) ≫ q (T.free.obj X) (T.free.obj Y))
  hom_inv_id := by
    apply hom_ext
    rw [Monad.Algebra.comp_f,fac_assoc,Monad.Algebra.id_f,comp_id]
    exact (universal (T.free.obj X) (T.free.obj Y)).free_eq.symm
  inv_hom_id := by
    apply free_ext
    erw [Monad.Algebra.comp_f,gen_assoc,assoc,fac,IsMonoidalMonad.unit_tensor,
      Monad.Algebra.id_f,comp_id]

@[reassoc] theorem freeIso_eq :
    q (T.free.obj X) (T.free.obj Y) ≫ (freeIso T X Y).hom.f = μ T.toFunctor X Y :=
  fac (free_bilin T X Y)

variable {T} (A : T.Algebra)

def leftMap : X ⊗ A.A ⟶ (prod (T.free.obj X) A).A :=
  (T.η.app X ▷ A.A) ≫ q (T.free.obj X) A

def rightMap : A.A ⊗ X ⟶ (prod A (T.free.obj X)).A :=
  (A.A ◁ T.η.app X) ≫ q A (T.free.obj X)

theorem leftMap_nat {A B : T.Algebra} (f : A ⟶ B) :
    leftMap X A ≫ (times (𝟙 (T.free.obj X)) f).f = (X ◁ f.f) ≫ leftMap X B := by
  unfold leftMap
  erw [assoc,second_nat,whisker_exchange_assoc]
  rfl

theorem rightMap_nat {A B : T.Algebra} (f : A ⟶ B) :
    rightMap X A ≫ (times f (𝟙 (T.free.obj X))).f = (f.f ▷ X) ≫ rightMap X B := by
  unfold rightMap
  erw [assoc,first_nat,whisker_exchange_assoc]

omit [MonoidalCategory C] [IsMonoidalMonad T] [HasReflexiveCoequalizers C]
  [Monad.PreservesColimitOfIsReflexivePair T.toFunctor] in
theorem algebra_beck : ReflexiveQuotient (Monad.FreeCoequalizer.topMap A)
    (Monad.FreeCoequalizer.bottomMap A) (Monad.FreeCoequalizer.π A) :=
  ⟨inferInstance,Monad.FreeCoequalizer.condition A,⟨Monad.beckAlgebraCoequalizer A⟩⟩

variable [InvertibleStrength T]
attribute [local instance] InvertibleStrength.left InvertibleStrength.right

instance split (X Y : C) : IsSplitEpi (μ T.toFunctor X Y) := by
  let s := T.η.app X ▷ T.obj Y
  have : IsIso (s ≫ μ T.toFunctor X Y) := InvertibleStrength.left X Y
  exact ⟨⟨⟨inv (s ≫ μ T.toFunctor X Y) ≫ s,by rw [assoc,IsIso.inv_hom_id]⟩⟩⟩

variable (T)

theorem left_free : IsIso (leftMap X (T.free.obj Y)) := by
  let g := (freeIso T X Y).hom.f
  have : IsIso g := T.forget.map_isIso (freeIso T X Y).hom
  have w : IsIso (leftMap X (T.free.obj Y) ≫ g) := by
    unfold leftMap g
    rw [assoc,freeIso_eq]
    exact InvertibleStrength.left X Y
  exact IsIso.of_isIso_comp_right _ g

theorem right_free : IsIso (rightMap X (T.free.obj Y)) := by
  let g := (freeIso T Y X).hom.f
  have : IsIso g := T.forget.map_isIso (freeIso T Y X).hom
  have w : IsIso (rightMap X (T.free.obj Y) ≫ g) := by
    unfold rightMap g
    rw [assoc,freeIso_eq]
    exact InvertibleStrength.right Y X
  exact IsIso.of_isIso_comp_right _ g

variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right

variable {T}
attribute [local instance] left_free right_free

theorem left_iso : IsIso (leftMap X A) :=
  ((beck A).map (tensorLeft X)).iso (underlying (second_exact (algebra_beck A) (T.free.obj X)))
    (leftMap X (T.free.obj (T.obj A.A))) (leftMap X (T.free.obj A.A)) _
    (leftMap_nat X _) (leftMap_nat X _) (leftMap_nat X _).symm

theorem right_iso : IsIso (rightMap X A) :=
  ((beck A).map (tensorRight X)).iso (underlying (first_exact (algebra_beck A) (T.free.obj X)))
    (rightMap X (T.free.obj (T.obj A.A))) (rightMap X (T.free.obj A.A)) _
    (rightMap_nat X _) (rightMap_nat X _) (rightMap_nat X _).symm

end CatLib.MonoidalEM
