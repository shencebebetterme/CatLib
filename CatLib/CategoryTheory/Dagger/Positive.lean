/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Dagger.Linear
public import CatLib.CategoryTheory.Dagger.Norm

/-! # Properness and positive squares

Properness alone is insensitive to a change of signs on objects. Positive
squares give the additional condition needed to recover C*-norms in the
semisimple case. Neither condition makes a choice of norm.
-/

@[expose] public section
namespace CatLib
open CategoryTheory

/-- A morphism with vanishing adjoint square is zero. -/
class IsProperDagger (C : Type*) [Category* C] [Preadditive C] [DaggerCategory C] : Prop where
  eq_zero_of_dagger_comp_self {X Y : C} (f : X ⟶ Y) (h : dagger f ≫ f = 0) : f = 0

theorem IsProperDagger.eq_zero_of_comp_dagger_self {C : Type*} [Category* C] [Preadditive C]
    [Linear ℂ C] [DaggerCategory C] [DaggerLinear C] [IsProperDagger C] {X Y : C}
    (f : X ⟶ Y) (h : f ≫ dagger f = 0) : f = 0 :=
  (dagger_eq_zero_iff f).mp (eq_zero_of_dagger_comp_self (dagger f)
    (by rwa [DaggerCategory.dagger_dagger]))

/-- Every adjoint square is a square in the endomorphism algebra of its source. -/
def IsCStarPositive (C : Type*) [Category* C] [DaggerCategory C] : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g

/-- The two algebraic positivity laws on a fixed dagger. -/
class PositiveDagger (D : Type*) [Category* D] [Preadditive D] [DaggerCategory D] :
    Prop extends IsProperDagger D where
  cstarPositive : IsCStarPositive D

instance (priority := low) CStarCategory.positiveDagger {C : Type*} [Category* C]
    [Preadditive C] [Linear ℂ C] [CStarCategory C] : PositiveDagger C where
  eq_zero_of_dagger_comp_self f := (CStarCategory.dagger_comp_eq_zero_iff f).mp
  cstarPositive := fun ⦃_ _⦄ f => CStarCategory.comp_dagger_positive f

end CatLib
