/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:30:07 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberDual.Full
public import CatLib.TensorCategory.DeligneMultiring
public import CatLib.TensorCategory.RelativeSequence.DualModel
public import CatLib.TensorCategory.CoendReconstruction.Antipode
public import CatLib.TensorCategory.Center.TranslationDimension
public import CatLib.HopfAlgebra.FiniteModuleRep.FiberTransport
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.HopfAlgebra.QuasiRep.GlobalDimension

/-! # The dual at a fiber functor with commutative coend -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFiberFunctor
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open MatrixCoefficient Functor.LaxMonoidal Functor.OplaxLeftLinear
open scoped TensorProduct MonoidalLeftAction CatLib.FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FiniteTensorCategory k C]
    (P : FiniteFiberFunctor k C)

namespace Dual
set_option quotPrecheck false
local notation "U" => P.F ⋙ (ModuleCat.isFG k).ι
variable [HasCoend (bifunctor (P.F ⋙ (ModuleCat.isFG k).ι))]
attribute [local instance] finite
local notation "H" => Coend (U)
variable [IsMulCommutative (Coend (P.F ⋙ (ModuleCat.isFG k).ι))]
    (V : FiniteModuleRep k (Coend (P.F ⋙ (ModuleCat.isFG k).ι)))
local notation "𝒟" => DualModuleCategory C P.Vec k
open Functor.LaxLeftLinear Functor.LeftLinear
open FiniteTensorCategory DualModuleCategory ShortComplex
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option synthInstance.maxSize 4096
variable [FiniteDimensional k (Coend (P.F ⋙ (ModuleCat.isFG k).ι))]
local instance repTensor : FiniteTensorCategory k (FiniteModuleRep k (H)) :=
  FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k (H))

def underlying : FiniteFiberFunctor k (FiniteModuleRep k (H)) :=
  (show FiberFunctor k (FiniteModuleRep k (H)) from
    { F := FiniteModuleRep.forget k (H), fiber := FiniteModuleRep.isFiberFunctor k (H) }).toFinite

instance additive : (functor P).Additive where
  map_add {V W} f g := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact ((underlying P).F ⋙ tensorRight (raw P m)).map_add (f := f) (g := g)

instance klinear : (functor P).Linear k where
  map_smul {V W} f r := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact ((underlying P).F ⋙ tensorRight (raw P m)).map_smul r f

variable [IsAlgClosed k]
local instance dualTensor : FiniteTensorCategory k (𝒟) :=
  finiteTensorOfIndecomposable k (Vec.exact P) (Vec.indecomposable P)

instance tensorFunctor : IsTensorFunctor k (functor P) := by
  obtain ⟨m,_,s⟩ := FiniteAbelianCategory.exists_projective_separator (C := P.Vec) k
  let := faithful_eval_of_separator (D := C) k P.Vec m s
  obtain ⟨_,_⟩ := actionRight_exact k (Vec.exact P) m
  let : (actionRight (𝒟) m).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (actionRight_exact k (Vec.exact P) m).2
  refine { exactSeq := fun S h => ?_ }
  apply ShortExact.reflects_shortExact_of_faithful (actionRight (𝒟) m)
  let := MultiringCategory.tensorRight_lex k (raw P m)
  let := (MultiringCategory.tensorRight_rex k (raw P m)).1
  exact h.map_of_exact ((underlying P).F ⋙ tensorRight (raw P m))

omit [IsMulCommutative (Coend (P.F ⋙ (ModuleCat.isFG k).ι))] in
/-- The source and the dual category have the same dimension, since
the coend is linearly dual to the algebra of natural endomorphisms. -/
theorem dimension :
    globalFPDim k (FiniteModuleRep k (H)) = globalFPDim k C := by
  have a := (FiniteModuleRep.isFiberFunctor k (H)).quasiFiberStructure.globalFPDim_eq_finrank_end
  have b := P.fiber.quasiFiberStructure.globalFPDim_eq_finrank_end
  rw [a,b,← (FiniteModuleRep.endAlgEquivOfLarge k (H)).toLinearEquiv.finrank_eq,
    (endEquivDual (U)).finrank_eq,Subspace.dual_finrank_eq]

theorem equivalence : (functor P).IsEquivalence := by
  apply (IsTensorFunctor.injectiveDimension k (functor P)).2.mp
  exact (dimension P).trans (globalFPDim_of_exact k (Vec.exact P) (Vec.indecomposable P))

/-- For a commutative coordinate algebra, the dual at the fiber functor
is the tensor category of its finite-dimensional modules. -/
def model : RelativeSequence.DualModel k C P.Vec (FiniteModuleRep k (H)) := by
  let := equivalence P
  exact ⟨(functor P).asEquivalence,monoidal P,additive P,klinear P⟩

end Dual
end CatLib.FiniteFiberFunctor
