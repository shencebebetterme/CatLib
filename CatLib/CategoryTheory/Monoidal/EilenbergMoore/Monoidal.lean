/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:51:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Coherence
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # The monoidal Eilenberg–Moore category and the forgetful functor -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
variable [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
attribute [local instance] has preserves
variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right
variable [InvertibleStrength T]
attribute [local instance] InvertibleStrength.left InvertibleStrength.right
attribute [local instance] left_iso right_iso
set_option backward.isDefEq.respectTransparency false

variable (T)

/-- The Eilenberg–Moore monoidal structure, with tensor given by the
reflexive quotient representing bilinear maps. -/
@[instance_reducible, local instance] def monoidal : MonoidalCategory T.Algebra where
  tensorObj A B := MonoidalEM.prod (T := T) A B
  whiskerLeft A {_ _} f := times (T := T) (𝟙 A) f
  whiskerRight f B := times (T := T) f (𝟙 B)
  tensorHom a b := times (T := T) a b
  tensorUnit := T.free.obj (𝟙_ C)
  associator A B D := MonoidalEM.associator A B D
  leftUnitor A := leftUnit A
  rightUnitor A := rightUnit A
  tensorHom_def f g := by rw [times_comp,comp_id,id_comp]
  id_tensorHom_id := by exact times_id
  tensorHom_comp_tensorHom a b c d := by exact times_comp a b c d
  whiskerLeft_id := by exact times_id
  id_whiskerRight := by exact times_id
  associator_naturality a b c := by exact natural_assoc_map a b c
  leftUnitor_naturality a := by exact left_natural a
  rightUnitor_naturality a := by exact right_natural a
  pentagon A B D E := by exact pentagon_law A B D E
  triangle A B := by exact triangle_law A B

@[instance_reducible, local instance] def forget : T.forget.LaxMonoidal where
  ε := T.η.app (𝟙_ C)
  μ A B := q (T := T) A B
  μ_natural_left f B := (first_nat f B).symm
  μ_natural_right A f := (second_nat A f).symm
  associativity A B D := forward_eq A B D
  left_unitality A := by
    change (λ_ A.A).hom = (T.η.app (𝟙_ C) ▷ A.A) ≫ q (T.free.obj (𝟙_ C)) A ≫ (leftUnit A).hom.f
    rw [← assoc]
    exact (leftUnit_eq A).symm
  right_unitality A := by
    change (ρ_ A.A).hom = (A.A ◁ T.η.app (𝟙_ C)) ≫ q A (T.free.obj (𝟙_ C)) ≫ (rightUnit A).hom.f
    rw [← assoc]
    exact (rightUnit_eq A).symm

theorem tensor_exact : Polyad.TensorExact T.Algebra where
  left A := ⟨fun {_ _} f g _ => by
    have h := ReflexiveQuotient.chosen f g
    apply preservesColimit_of_preserves_colimit_cocone h.colimit.some
    exact (isColimitMapCoconeCoforkEquiv (tensorLeft A) h.condition).symm
      (second_exact h A).colimit.some⟩
  right A := ⟨fun {_ _} f g _ => by
    have h := ReflexiveQuotient.chosen f g
    apply preservesColimit_of_preserves_colimit_cocone h.colimit.some
    exact (isColimitMapCoconeCoforkEquiv (tensorRight A) h.condition).symm
      (first_exact h A).colimit.some⟩

end CatLib.MonoidalEM
