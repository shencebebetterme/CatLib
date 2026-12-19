/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:11:25 +08:00
-/
module

public import CatLib.TensorCategory.Center.FiniteInduction
public import CatLib.TensorCategory.Center.TransportedInduction
public import CatLib.TensorCategory.Crossed.TwistedLocalTransport

/-! # Descending a prescribed braided equivalence of centers -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory Limits
open scoped CentralMonObj
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

attribute [local instance] FusionCenter.centerRigid
variable {k : Type*} [Field k] [IsAlgClosed k] {B C : Type*} [Category* B] [Category* C]
  [FiniteTensorCategory k B] [FiniteTensorCategory k C]
  {I : B ⥤ Center B} (a : Center.forget B ⊣ I)
  (E : LinearBraidedEquivalence k (Center B) (Center C))
  {J : C ⥤ Center C} (b : Center.forget C ⊣ J)
set_option backward.isDefEq.respectTransparency false

/-- A monomorphism from the transported canonical algebra suffices for
descent. The tensor equivalence of the bases induces the prescribed
braided equivalence up to monoidal isomorphism. -/
theorem induced_of_canonical_embedding (f : transportedAlgebra a E ⟶ TensorFunctor.inducedUnitAlgebra b)
    [Mono f.hom] :
    ∃ (P : B ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear k),
      E.Isomorphic (FusionCenter.linearMapEquivalence P) := by
  let := finiteTensor k B
  let := finiteTensor k C
  let := isIso_of_mono_transportedAlgebra a E b f
  let L := TensorFunctor.inducedUnitAlgebra a
  let M := TensorFunctor.inducedUnitAlgebra b
  let K := FusionCenter.inducedModules a
  let K' := FusionCenter.inducedModules b
  let H := E.reverse
  let := reverseBraiding (Center B)
  let := reverseBraiding (Center C)
  let : IsCommMonObj L.X := FusionCenter.inducedUnit_commutative_reverse a
  let : IsCommMonObj M.X := FusionCenter.inducedUnit_commutative_reverse b
  let : CentralMonObj L.X := RightModules.braidedCentralMonObj L
  let : CentralMonObj M.X := RightModules.braidedCentralMonObj M
  let d := GaloisAlgebra.braidedBaseChange (F := H.equiv.functor) (A := L) (B := M) (asIso f).symm
  let : K.IsEquivalence := inducedModules_isEquivalence k a
  let : K'.IsEquivalence := inducedModules_isEquivalence k b
  let : K.Additive := Functor.additive_of_preserves_binary_products _
  let : K'.Additive := Functor.additive_of_preserves_binary_products _
  let : K.Linear k := (inferInstance : (inducedModulesEquivalence k a).functor.Linear k)
  let : K'.Linear k := (inferInstance : (inducedModulesEquivalence k b).functor.Linear k)
  let : K.Monoidal := inducedModulesMonoidal k a
  let : K'.Monoidal := inducedModulesMonoidal k b
  let : K'.asEquivalence.functor.Additive := (inferInstance : K'.Additive)
  let : K'.asEquivalence.functor.Linear k := (inferInstance : K'.Linear k)
  let : K'.asEquivalence.functor.Monoidal := (inferInstance : K'.Monoidal)
  let := K'.asEquivalence.inverseMonoidal
  let P := (K ⋙ d.functor) ⋙ K'.asEquivalence.inverse
  let : P.Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨P,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  apply FusionCenter.finite_induced_of_forget E P
  exact FusionCenter.descend_between H.equiv.functor (Center.forget B) (Center.forget C) K K'
    d.functor (rightModuleMonad L.X).free (rightModuleMonad M.X).free
    ⟨FusionCenter.freeInduction a,FusionCenter.freeInduction_finite k a⟩
    ⟨FusionCenter.freeInduction b,FusionCenter.freeInduction_finite k b⟩
    ⟨d.freeComparison,d.freeComparison_monoidal⟩

end CatLib.CentralEnd
