/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:28:28 +08:00
-/
import CatLib.FusionCategory.Morita.ProductClasses

/-! # Comparing two universal products via central transport -/

open CategoryTheory MonoidalCategory CatLib CatLib.BimoduleTensorProduct
noncomputable section
universe u
variable {k : Type u} [Field k] {C D E : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    {T U : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier}
    {F : Center C ⥤ Center D} [F.Monoidal] {G : Center D ⥤ Center E} [G.Monoidal]
    (e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))
    (d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E))
    {H : Center C ⥤ Center E} [H.Monoidal]
    (f : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E))
    [IsAlgClosed k] [CharZero k] (p : P.HasInverse)

example {v : F ⋙ G ≅ H} (h : T.Realizes e d f v) (h' : U.Realizes e d f v) :
    ∃ i : T.tensor.obj ≅ U.tensor.obj, BalancedBifunctor.IsLinearIso T.outer U.outer i :=
  (h.isEquivalent_iff h' p).mpr rfl

example (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier) :
    Quotient (pairingSetoid M N P) ≃ { v : F ⋙ G ≅ H // v.hom.IsMonoidal } :=
  transportEquiv e d f p T

#print axioms BalancedBifunctor.IsLinearIso.central
#print axioms BalancedBifunctor.pairLeftIso
#print axioms BalancedBifunctor.pairRightIso
#print axioms BimoduleTensorProduct.exists_pair_left
#print axioms BimoduleTensorProduct.exists_pair_right
#print axioms BimoduleTensorProduct.exists_pair_equivalence
#print axioms BimoduleTensorProduct.isEquivalent_iff_preservedBy_id
#print axioms BimoduleTensorProduct.Realizes.isEquivalent_iff
#print axioms BimoduleTensorProduct.existsUnique_transport
#print axioms BimoduleTensorProduct.transportEquiv
#print axioms BimoduleTensorProduct.transportEquiv_spec
