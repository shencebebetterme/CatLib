/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:05:57 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Transpose
public import CatLib.TensorCategory.Factorization.OppositeEndpoint
public import CatLib.TensorCategory.Module.MoritaCompositionWitness

/-! # The common dual of corresponding exact modules -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.DualModel
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
set_option backward.isDefEq.respectTransparency false
open DualModuleCategory
variable {k : Type v} [Field k] {A B R M L Q : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} R]
    [Category.{v} M] [Category.{v} L] [Category.{v} Q]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k Q]
    [Abelian R] [Linear k R] [FiniteAbelianCategory k R]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [MonoidalLeftAction A R] [LinearModuleCategory A R k]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B L] [LinearModuleCategory B L k]
    (e : MoritaDualEquivalence (C := A) (D := B) k R)
    (ex : IsExactModuleAction A R) (nr : ∃ r : R, ¬ IsZero r)
    (em : IsExactModuleAction A M)

local notation "D₀" => (DualModuleCategory A R k)ᴹᵒᵖ
local notation "H" => RightExactModuleFunctor A R M k

/-- The module corresponding to M under a weak Morita equivalence
is the category of module functors from the Morita module R to M,
transported along the specified tensor equivalence. -/
def Sends : Prop :=
  letI := e.reverseEquivalence.inverseMonoidal
  letI := RestrictAction.action e.reverseEquivalence.inverse L
  Nonempty (ModuleEquivalence (D₀) L (H))

section
attribute [local instance] FiniteTensorCategory.reverseTensor

/-- A chosen endpoint dual supplies a Morita witness, with one
additional tensor reversal on the endpoint. -/
def witness (b : DualModel k B L Q) :
    MoritaDualEquivalence (C := B) (D := Qᴹᵒᵖ) k L := by
  letI := b.monoidal
  let := b.linear
  let := b.additive
  refine { equiv := (mopMopEquivalence Q).trans b.equiv
           monoidal := (inferInstance : ((mopMopEquivalence Q).functor ⋙ b.equiv.functor).Monoidal)
           linear := ?_ }
  intro X Y r f g l
  change (b.equiv.functor.map (r • f.unmop + g.unmop)).unmop.hom.hom.app l = _
  rw [Functor.map_add,Functor.map_smul]
  rfl

/-- Read a Morita witness as a dual model with a reversed endpoint. -/
def ofWitness (e : MoritaDualEquivalence (C := A) (D := Q) k M) :
    DualModel k A M Qᴹᵒᵖ :=
  ⟨e.equiv,inferInstance,inferInstance,inferInstance⟩

end

/-- Local equivalence on module functors identifies the two endpoint
duals for any corresponding pair of exact modules. -/
def common_witness (h : Sends (M := M) (L := L) e)
    (t : MoritaDualEquivalence (C := B) (D := Q) k L) :
    MoritaDualEquivalence (C := A) (D := Q) k M := by
  let d := reverseFiniteMultitensorOfExact k ex
  let : RigidCategory (D₀) := d.rigid
  let : Abelian (D₀) := d.abelian
  let : Linear k (D₀) := d.linear
  let := e.reverseEquivalence.inverseMonoidal
  let r := e.reverseEquivalence.inverse
  let : r.Additive := Functor.additive_of_preserves_binary_products _
  let := RestrictAction.action r L
  let := RestrictAction.linear (M := L) r k
  let t' := t.restrictAlong r
  let T := Classical.choice h
  let := RightExactModuleFunctor.abelian k A R M
  let := precompositionLinearModuleCategory k ex em
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let t'' := t'.transport T
  let G := moritaHomEquivalence k R ex em em (faithful_of_nonzero (C := A) k nr)
  let : G.functor.Monoidal := moritaHom_monoidal k R em
  let : G.functor.Linear k := moritaHom_linear k R em em
  exact MoritaDualEquivalence.ofEndComparison G t''

end CatLib.RelativeSequence.DualModel
