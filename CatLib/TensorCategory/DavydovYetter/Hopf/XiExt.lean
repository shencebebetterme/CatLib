/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:51:15 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.XiFormula
public import CatLib.TensorCategory.DavydovYetter.Hopf.DoubleExt
public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalAdjunction

/-! # Induction, restriction and relative Ext for a factorizable Hopf algebra

FGS Proposition 5.6 for arbitrary coefficients, including the isomorphism
of complexes before passing to cohomology.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "B" => reconstructed k H
open QuasitriangularStructure
open scoped ModuleCat
local notation "T" => H ⊗[k] H
variable (q : QuasitriangularStructure k H)
local notation "Ξ" => xi k H q
variable (hq : q.IsFactorizable)
local notation "D₀" => FiniteModuleRep k (B)
local notation "T₀" => FiniteModuleRep k (T)
local notation "H₀" => FiniteModuleRep k H
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "U" => FiniteModuleRep.restrict k (Bialgebra.comulAlgHom k H)
local notation "a" => Diagonal.adjunction k H
local notation "b" => inductionAdjunction k H
local notation "F" => FiniteModuleRep.restrict k (Ξ)
local notation "I" => FiniteModuleRep.unit k (T)
local notation "J" => FiniteModuleRep.unit k (B)

/-- The functor Ξ* of FGS §5.5. -/
def xiRestriction : (T₀) ≌ (D₀) :=
  restrictEquivalence k (xiEquiv k H q hq)

local notation "E" => xiRestriction k H q hq

/-- The two restriction functors agree by the identity on every vector space. -/
def xiForget : (U) ≅ (F) ⋙ (V) :=
  NatIso.ofComponents (fun X => FiniteModuleRep.isoMk (Iso.refl X.V) (fun h x => by
    change X.ρ (comul (R := k) h) x = X.ρ (Ξ (ofAlgebra k H h)) x
    rw [xi_ofAlgebra])) (by intros; rfl)

/-- Pullback preserves the tensor unit by the identity on the field. -/
def xiUnit : (F).obj (I) ≅ (J) :=
  FiniteModuleRep.isoMk (Iso.refl (ModuleCat.of k k)) (fun t x => by
    change k at x
    change counit (R := k) (Ξ t) * x = counit (R := k) t * x
    rw [xi_counit])

instance : (E).functor.Additive := inferInstanceAs (F).Additive
instance : (E).functor.Linear k := inferInstanceAs ((F).Linear k)

/-- Induction is identified by the mate of `xiForget`. -/
def xiInduction : inductionFunctor k H ≅ Diagonal.induction k H ⋙ (E).functor :=
  NatIso.ofComponents (fun X => asIso (CatLib.Bar.freeComparison (a) (b) (E)
    (xiForget k H q) X)) (fun f => CatLib.Bar.freeComparison_natural (a) (b) (E)
      (xiForget k H q) f)

variable (X Y : FiniteModuleRep k (H ⊗[k] H))

def xiComplexIso :
    CatLib.Bar.complex (b).counit ((F).obj X) k ((F).obj Y) ≅
      CatLib.Bar.complex (a).counit X k Y :=
  (CatLib.Bar.equivalentIso (a) (b) (E) (xiForget k H q) k X Y
    (Iso.refl _) (Iso.refl _)).symm

/-- FGS Proposition 5.6. -/
def xiExtEquiv (n : ℕ) :
    CatLib.Bar.relativeExt (b) ((F).obj X) k ((F).obj Y) n ≃ₗ[k]
      CatLib.Bar.relativeExt (a) X k Y n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (xiComplexIso k H q hq X Y)).toLinearEquiv

end CatLib.DavydovYetter.Hopf
