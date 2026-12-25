/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:51:48 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Internal.Curry
public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Tensor


/-! # The equivalences of equation (6)
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Internal
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w v₁ v₂ v₃ u₁ u₂ u₃
variable (k : Type u) [CommRing k]
  (C : Type u₁) (D : Type u₂) (E : Type u₃)
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [Linear k C] [Linear k D] [Linear k E]

def swap : Birex k C D E ⥤ Birex k D C E :=
  (bilinear k D C E).lift
    ((bilinear k C D E).ι ⋙ (Functor.whiskeringLeft _ _ E).obj (CategoryTheory.Prod.swap D C))
    (fun T => ⟨T.property.2,T.property.1⟩)

instance : (swap k C D E).IsEquivalence :=
  Functor.IsEquivalence.mk' (swap k D C E) (Iso.refl _) (Iso.refl _)

instance : (swap k C D E).Linear k := ⟨fun _ _ => rfl⟩

section

variable {k C D E} (T : Birex k C D E)
variable (Z : Type v) [Category.{w} Z] [Preadditive Z] [Linear k Z]

instance : (precompose T Z).Linear k := ⟨fun _ _ => rfl⟩

variable [HasFiniteColimits Z] [(precompose T Z).IsEquivalence]

/-- Use the given tensor product in the first variable. -/
def left : Rex k E Z ≌ Rex k C (Rex k D Z) :=
  (precompose T Z ⋙ curry k C D Z).asEquivalence

/-- The other orientation of the tensor-Hom equivalence. -/
def right : Rex k E Z ≌ Rex k D (Rex k C Z) :=
  (precompose T Z ⋙ swap k C D Z ⋙ curry k D C Z).asEquivalence

instance : (left T Z).functor.Linear k :=
  inferInstanceAs ((precompose T Z ⋙ curry k C D Z).Linear k)

instance : (right T Z).functor.Linear k :=
  inferInstanceAs ((precompose T Z ⋙ swap k C D Z ⋙ curry k D C Z).Linear k)

end

section
variable (R : Type u) [CommRing R]
  (A B : Type u) [SmallCategory A] [SmallCategory B]
  [Preadditive A] [Preadditive B] [Linear R A] [Linear R B]
  [HasFiniteColimits A] [HasFiniteColimits B]
  (Z : Type v) [Category.{u} Z] [Preadditive Z] [Linear R Z] [HasFiniteColimits Z]

/-- Both equivalences for the small category of pairs. -/
def equivalences : (Rex R A (Rex R B Z) ≌ Rex R (Pairs.Tensor R A B) Z) ×
    (Rex R (Pairs.Tensor R A B) Z ≌ Rex R B (Rex R A Z)) := by
  have := Pairs.tensor_equivalence R A B Z
  exact ⟨(left (Pairs.tensor R A B) Z).symm,right (Pairs.tensor R A B) Z⟩

end

end CatLib.Kelly.Internal
