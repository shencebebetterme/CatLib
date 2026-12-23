/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:30:03 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.Standard
public import CatLib.TensorCategory.Factorization.ReverseTensor
public import CatLib.HopfAlgebra.FiniteModuleRep.Opposite

/-! # Reversing the dual at the quotient to use the ordinary convolution dual -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.Standard
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u

open MonoidalOpposite MatrixCoefficient TensorExactSequence
variable (k H : Type u) [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {B C : Type (u+1)} [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C]
attribute [local instance] FiniteTensorCategory.reverseTensor QuantumDouble.dualHopfAlgebra
  finDual dualCop tensor dualTensor small existsU fin
variable {i : FiniteModuleRep k H ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {F : B ⥤ C} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (s : TensorExactSequence i F)
local notation "U" => forget k H
local notation "W" => TensorExactSequence.fiber k (i:=i) (F:=F)
local notation "V" => (s.vectors k).F ⋙ (ModuleCat.isFG k).ι
local notation "D" => WithConv (Module.Dual k H)
local notation "Q" => FiniteModuleRep k (Coopposite (D))

variable (e : letI := s.fiberMonoidal k
              MonoidallyIsomorphic (forget k H) (TensorExactSequence.fiber k (i:=i) (F:=F)))

open FiniteFactorization
local notation "A" => FiniteModuleRep k (D)
local instance repTensor : FiniteTensorCategory k (A) :=
  finiteTensorCategory (finite_antipode_bijective k (D))

include e in
/-- With the bimodule convention, the factors are Rep(H*) and C. -/
theorem ordinary_reversed :
    letI := RestrictAction.action F C
    letI := RestrictAction.linearOfTensorFunctor F C k
    ∃ (L : Type (u+1)) (_ : Category.{u} L) (_ : FiniteTensorCategory k L)
      (_ : DualModel k B C L)
      (r : (A) ⥤ Lᴹᵒᵖ) (_ : r.Monoidal) (_ : r.Additive) (_ : IsTensorFunctor k r) (_ : r.Full)
      (p : C ⥤ Lᴹᵒᵖ) (_ : p.Monoidal) (_ : p.Additive)
      (_ : IsTensorFunctor k p) (_ : p.Full),
      Exact (k := k) r p := by
  let := RestrictAction.action F C
  let := RestrictAction.linearOfTensorFunctor F C k
  obtain ⟨L,_,_,d,j,_,_,_,_,q,_,_,_,_,x⟩ := ordinary_factorization k H s e
  let E := cooppositeEquivalence k (D)
  let : E.inverse.Monoidal := inferInstanceAs (cooppositeEquivalence k (D)).inverse.Monoidal
  let : E.inverse.Additive := ⟨by intros; rfl⟩
  let : E.inverse.Linear k := ⟨fun _ _ => rfl⟩
  let := TensorFunctor.limits k (F:=q)
  let := TensorFunctor.colimits k (F:=q)
  let : IsTensorFunctor k (E.inverse ⋙ q) := { exactSeq := fun _ h => h.map_of_exact _ }
  let X : Diagram k (A)ᴹᵒᵖ Cᴹᵒᵖ := {
    middle := L
    first := j
    second := E.inverse ⋙ q
    exact := by
      constructor
      · rintro Z hj ⟨a,⟨u⟩⟩
        exact x.disjoint Z hj ⟨E.inverse.obj a,⟨u⟩⟩
      · intro P hp Y hq Z
        let : Projective (E.inverse.obj Y) := (E.symm.map_projective_iff Y).mpr hq
        exact x.exact P (E.inverse.obj Y) Z
      · intro z
        obtain ⟨c,a,_,_,⟨v⟩⟩ := x.decompose z.rep
        exact ⟨c,E.functor.obj a,z.rep,v.hom,𝟙 _,inferInstance,inferInstance⟩ }
  refine ⟨X.middle,inferInstance,inferInstance,d,X.swappedFirst,
    X.swapTensor.firstMonoidal,X.swapTensor.firstAdditive,X.swapTensor.firstTensor,
    X.swapTensor.firstFull,X.reverse.swappedFirst,X.reverse.swapTensor.firstMonoidal,
    X.reverse.swapTensor.firstAdditive,X.reverse.swapTensor.firstTensor,
    X.reverse.swapTensor.firstFull,?_⟩
  constructor
  · rintro Z ⟨a,⟨u⟩⟩ ⟨c,⟨v⟩⟩
    obtain ⟨n,⟨w⟩⟩ := X.exact.disjoint Z.unmop ⟨mop c,⟨v.unmop⟩⟩ ⟨mop a,⟨u.unmop⟩⟩
    exact ⟨n,⟨w.mop ≪≫ (mopFunctor X.middle).mapBiproduct _⟩⟩
  · intro P hp Y hy Z
    let : Projective (mop P) := ((mopEquiv (A)).map_projective_iff P).mpr hp
    let : Projective (mop Y) := ((mopEquiv C).map_projective_iff Y).mpr hy
    exact ((mopEquiv X.middle).map_projective_iff _).mpr
      (Projective.of_iso (α_ _ _ _) (X.exact.exact (mop Y) (mop P) Z.unmop))
  · intro z
    let : Simple z.rep.unmop := simple_obj (unmopEquiv X.middle).functor z.rep
    obtain ⟨c,a,_,_,⟨v⟩⟩ := X.exact.decompose z.rep.unmop
    exact ⟨a.unmop,c.unmop,z.rep,v.mop.hom,𝟙 _,inferInstance,inferInstance⟩

end CatLib.FiniteModuleRep.Standard
