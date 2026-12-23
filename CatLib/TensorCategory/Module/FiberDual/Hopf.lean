/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:31:21 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberDual.Equivalence
public import CatLib.TensorCategory.RelativeSequence.Transpose
public import CatLib.HopfAlgebra.FiniteModuleRep.DualCoend
public import CatLib.TensorCategory.CoendReconstruction.RingFiberPair

/-! # The tensor dual of Rep(H) at the standard fiber functor

Basak–Gelaki, §5. The inverse antipode takes the opposite coend to
the coopposite of the convolution dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.Standard
open CategoryTheory Limits MonoidalCategory MatrixCoefficient QuantumDouble
open scoped CatLib.FiniteVectorSpaces TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "R" => FiniteModuleRep k H
local notation "U" => forget k H
local notation "D" => WithConv (Module.Dual k H)
attribute [local instance] dualHopfAlgebra
local instance finDual : FiniteDimensional k (D) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm
local instance dualCop : HopfAlgebra k (Coopposite (D)) :=
  Coopposite.hopfAlgebra (finite_antipode_bijective k (D))

local instance tensor : FiniteTensorCategory k (R) :=
  finiteTensorCategory (finite_antipode_bijective k H)
local instance dualTensor : FiniteTensorCategory k (FiniteModuleRep k (Coopposite (D))) :=
  finiteTensorCategory (finite_antipode_bijective k (Coopposite (D)))

def fiber : FiniteFiberFunctor k (R) :=
  (show FiberFunctor k (R) from ⟨U,isFiberFunctor k H⟩).toFinite

local notation "P" => fiber k H
set_option quotPrecheck false
local notation "V" => (P).F ⋙ (ModuleCat.isFG k).ι
local notation "Q" => Coend (V)
local instance fin (X : R) : FiniteDimensional k ((U).obj X) := inferInstanceAs (FiniteDimensional k X.V)
local instance finV (X : R) : FiniteDimensional k ((V).obj X) := (isFiberFunctor k H).finite X
local instance small : EssentiallySmall.{u} (R) := FiniteAbelianCategory.essentiallySmall k (R)
local instance existsU : HasCoend (bifunctor (U)) :=
  (show RingFiberPair k from { C := R, F := U, fiber := isFiberFunctor k H }).coendExists
local instance existsV : HasCoend (bifunctor (V)) := existsU k H
local instance finite : FiniteDimensional k (Q) := DualCoend.finite k H

/-- Recovery of the convolution dual with the actual monoidal structure
on the forgetful functor through finite vector spaces. -/
def coordinates : Q ≃ₐc[k] D := by
  let E : (R) ≌ (R) := CategoryTheory.Equivalence.refl
  let : E.functor.Monoidal := inferInstanceAs (𝟭 (R)).Monoidal
  let i : (V) ≅ E.functor ⋙ (U) := Iso.refl (U)
  let : i.hom.IsMonoidal := by
    constructor
    · change (𝟙 _ ≫ Functor.LaxMonoidal.ε (U)) ≫ 𝟙 _ =
        Functor.LaxMonoidal.ε (U) ≫ (U).map (𝟙 _)
      rw [(U).map_id,Category.id_comp]
    · intro X Y
      change (𝟙 _ ≫ Functor.LaxMonoidal.μ (U) X Y) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ (U) X Y ≫ (U).map (𝟙 _)
      simp only [(U).map_id,Category.id_comp,id_tensorHom_id]
  exact (pushBialgEquiv (V) (U) E i).trans (DualCoend.equivalence k H)

/-- Writing the module constraint on the left requires reversing the
matrix coefficient product. The antipode trades this for the reversed coproduct. -/
def reversed : (Q)ᵐᵒᵖ ≃ₐc[k] Coopposite (D) :=
  (MulOpposite.cooppositeEquivOp (finite_antipode_bijective k (Q))).symm.trans
    (DualCoend.coopposite k (coordinates k H))

/-- The standard dual model at Vec, with no commutativity assumption on H
or its dual. -/
def model [IsAlgClosed k] :
    RelativeSequence.DualModel k (R) (P).Vec (FiniteModuleRep k (Coopposite (D))) :=
  FiniteFiberFunctor.Dual.modelAlong (P) (reversed k H)

open MonoidalLeftAction
open scoped MonoidalLeftAction

/-- Evaluation by the dual is the standard fiber action on the same Vec,
including its tensor and unit constraints. -/
theorem evaluation [IsAlgClosed k] :
    (model k H).evalAction =
      (show MonoidalLeftAction (FiniteModuleRep k (Coopposite (D))) (P).Vec from
        FiniteFiberFunctor.Vec.action (fiber k (Coopposite (D)))) := by
  refine RelativeSequence.DualModel.action_ext _ _ rfl HEq.rfl HEq.rfl ?_ ?_
  · apply heq_of_eq
    funext X Y m
    apply Iso.ext
    rfl
  · apply heq_of_eq
    funext m
    apply Iso.ext
    rfl

end CatLib.FiniteModuleRep.Standard
