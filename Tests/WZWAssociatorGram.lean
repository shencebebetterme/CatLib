/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:56:57 +08:00
-/
import CatLib.Models.WZW.TracePairing
import CatLib.FusionCategory.Unitarity.AssociatorGram

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
open DaggerCategory Strictification
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (t : DynkinType) (k : ℕ)

example :
    ∃ (P : ObjectPresentation.{0,0,1,0} ℂ (AlcoveQuotient t k))
      (_ : CStarCategory P.Obj),
      (∀ X Y Z S : P.Obj, (Z ≅ X) → gramDet S (α_ X Y Z) = 1) ∧
      (∀ X Y Z S : P.Obj, (Z ≅ X) → Module.finrank ℂ (S ⟶ (X ⊗ Y) ⊗ Z) = 1 →
        ∀ f : S ⟶ (X ⊗ Y) ⊗ Z, f ≫ (α_ X Y Z).hom ≫ dagger (α_ X Y Z).hom = f) ∧
      (∀ (X S : P.Obj) (n : ℕ), gramDet S (appendIso (List.replicate n X) [X]) = 1) ∧
      (RibbonCategory.ribbon (C := AlcoveQuotient t k)).toBraidingTwist.toPivotal.PositivePairing
        P.eval := by
  obtain ⟨P,d,b,_,_,_,_,_,a,h,l,r,_,q⟩ := alcoveQuotient_hasBinaryDagger t k
  have g (X Y Z S : P.Obj) (e : Z ≅ X) : gramDet S (α_ X Y Z) = 1 :=
    gramDet_associator_of_unitary S a h X Y Z (CStarCategory.phase_unitary e)
  exact ⟨P,d,g,fun X Y Z S e => gram_eq_id_of_finrank_one S _ (g X Y Z S e),
    gramDet_append_letter a h l r,q⟩

#print axioms DaggerCategory.gramDet_hexagon
#print axioms DaggerCategory.gramDet_associator_of_unitary
#print axioms associator_unitary_of_multiplicity_free
#print axioms Strictification.gramDet_append_letter
#print axioms Strictification.tensor_powers_letter_adj
