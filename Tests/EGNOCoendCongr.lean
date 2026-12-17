/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:37:38 +08:00
-/
import CatLib.HopfAlgebra.CoendCongr
import CatLib.CategoryTheory.Abelian.BasicFiberUniqueness

open CategoryTheory CategoryTheory.Limits Module CatLib.MatrixCoefficient

noncomputable section
universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C]
    {F G : C ⥤ ModuleCat.{u} k} [HasCoend (bifunctor F)] [HasCoend (bifunctor G)]
    [∀ X, FiniteDimensional k (F.obj X)] [∀ X, FiniteDimensional k (G.obj X)] (e : F ≅ G)

example : Coend F ≃ₗc[k] Coend G := coendCongr e

example (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    coendCongr e (coeff F X φ x) =
      coeff G X ((e.inv.app X).hom.dualMap φ) ((e.hom.app X).hom x) :=
  coendCongr_coeff e X φ x

example [Abelian C] [Linear k C] [CatLib.FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [G.Linear k] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (h : ∀ (S : C) [Simple S], Module.finrank k (F.obj S) = Module.finrank k (G.obj S)) :
    Nonempty (Coend F ≃ₗc[k] Coend G) :=
  (CatLib.FiniteAbelianCategory.nonempty_iso_of_finrank_simple k F G h).map coendCongr

#check coendCongr
#check coendCongr_coeff
#print axioms pair_comul
#print axioms evaluate_transport
#print axioms coendCongr
#print axioms coendCongr_trans
