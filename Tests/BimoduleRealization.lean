/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:14:44 +08:00
-/
import CatLib.FusionCategory.Morita.BimoduleRealization

open CatLib CategoryTheory MonoidalCategory MonoidalOpposite Limits
open CatLib.TensorCategory CatLib.FusionCenter CatLib.FiniteSemisimpleBimoduleCategory
attribute [local instance] linearModule rightAdd oppositeEnd_monoidalPreadditive
  oppositeEnd_monoidalLinear

universe v
-- The realization keeps both the closedness and the prescribed pair.
example {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C D X : Type v}
    [Category.{v} C] [Category.{v} D] [Category.{v} X]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k X]
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (nc : ¬ IsZero (𝟙_ C)) (nd : ¬ IsZero (𝟙_ D))
    (P : Center C × Center D ⥤ Center X) [P.Monoidal] (h : IsDeligneProduct k P)
    (b : letI := reverseBraiding (Center C); IsProdBraided P) :
    ∃ (M : FiniteSemisimpleBimoduleCategory.{v,v} k C D)
      (F : X ⥤ (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ)
      (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear k) (_ : F.IsEquivalence),
      IsDeligneProduct k M.centerPair ∧ MonoidallyIsomorphic M.centerPair (P ⋙ mapEquivalence F) := by
  obtain ⟨M, ⟨m,nz⟩, F, _, _, _, _, e⟩ := exists_of_centerPair hc hd nc nd P h b
  exact ⟨M, F, inferInstance, inferInstance, inferInstance, inferInstance,
    M.centerPair_closed hc hd m nz, e⟩

#print axioms IsDeligneProduct.exists_reversing_equivalence
#print axioms DeligneTensorProduct.exists_module_of_centerPair
#print axioms FiniteSemisimpleBimoduleCategory.exists_of_centerPair
