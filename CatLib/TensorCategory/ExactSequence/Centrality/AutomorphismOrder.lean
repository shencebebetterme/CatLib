/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:04:17 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.DualPoints
public import CatLib.TensorCategory.ExactSequence.Centrality.CentralAutomorphisms

/-! # Divisibility for the automorphism group of the induced central algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
open CategoryTheory Limits MonoidalCategory TensorFunctor RelativeCenter
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

local notation "A" => inducedUnitAlgebra b
local notation "Z" => inducedUnitAlgebra (Sigma.snd (liftRight b))

attribute [local instance] FiniteFunctions.characterGroup

include a in
/-- The order conclusion of Lemma 5.12, using Nichols–Zoeller on the dual. -/
theorem central_order :
    Nat.card (Aut (Z)) ∣ Module.finrank k (s.induced k).val :=
  letI := s.induced_finite k
  (Subgroup.card_dvd_of_injective (s.centralCharacters k a b)
    (s.centralCharacters_injective k a b)).trans (FiniteFunctions.card_characters_dvd k _)

include a s in
theorem central_order_end : Nat.card (Aut (Z)) ∣ Module.finrank k ((A).X ⟶ (A).X) := by
  rw [(s.endDual k a b).finrank_eq, Subspace.dual_finrank_eq]
  exact s.central_order k a b

end CatLib.TensorExactSequence
