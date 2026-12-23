/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:06:16 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.ExchangeAction
public import CatLib.TensorCategory.Factorization.ExtensionPartner

/-! # The exact dual of the mixed module category -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.DualModel
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear

open RelativeSequence Functor.OplaxLeftLinear Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteTensorCategory.reverseTensor
variable {k : Type v} [Field k] {B N W Z : Type*}
    [Category.{v} B] [Category.{v} N] [Category.{v} W] [Category.{v} Z]
    [FiniteTensorCategory k B] [FiniteTensorCategory k Z]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    (b : DualModel k B N Z)
local notation "D₀" => (DualModuleCategory B N k)ᴹᵒᵖ
local notation "H" => RightExactModuleFunctor B N W k
local notation "F" => reversedFunctor b.equiv.functor

variable {Q : Type*} [Category.{v} Q] [FiniteTensorCategory k Q]

variable {U : Type*} [Category.{v} U] [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
attribute [local instance] RightExactModuleFunctor.abelian

/-- Transport the dual of the mixed functors to any small linear model U.
The source tensor equivalence identifies the precomposition action. -/
theorem precomposition_transport (r : Z ⥤ (D₀)) [r.Monoidal] [r.IsEquivalence] [r.Additive]
    [r.Linear k] (a : MoritaDualEquivalence (C:=B) (D:=Q) k W)
    (e : (H) ≌ U) [e.functor.Linear k] (en : IsExactModuleAction B N)
    (nn : ∃ n : N, ¬ IsZero n) (ew : IsExactModuleAction B W) :
    letI := RestrictAction.action r (H)
    letI := LinearAction.along Z e.symm
    ∃ hlin : LinearModuleCategory Z U k,
      letI := hlin
      TransitiveAction Z U ∧ (∃ h : U, ¬ IsZero h) ∧
      Nonempty (MoritaDualEquivalence (C:=Z) (D:=Q) k U) := by
  let d := reverseFiniteMultitensorOfExact k en
  let : RigidCategory (D₀) := d.rigid
  let : Abelian (D₀) := d.abelian
  let : Linear k (D₀) := d.linear
  let := RightExactModuleFunctor.abelian k B N W
  obtain ⟨fin,lin,et⟩ := moritaImage k en ew
  let G := moritaHomEquivalence k N en ew ew (faithful_of_nonzero (C := B) k nn)
  let : G.functor.Monoidal := moritaHom_monoidal k N ew
  let : G.functor.Linear k := moritaHom_linear k N ew ew
  let : G.symm.functor.Monoidal := G.inverseMonoidal
  let : G.symm.functor.Linear k := CategoryTheory.Equivalence.inverseLinear k G
  let t := MoritaDualEquivalence.ofEndComparison G.symm a
  let := RestrictAction.action r (H)
  let := RestrictAction.linear r (M := H) k
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.symm.functor.Linear k := CategoryTheory.Equivalence.inverseLinear k e
  let := LinearAction.along Z e.symm
  let := LinearAction.linearAlong Z e.symm k
  let T : ModuleEquivalence Z U (H) :=
    { toFunctor := e.inverse, linear := LinearAction.alongLinear Z e.symm }
  let : T.inverse.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.inverse.toModuleFunctor
  let v := (t.restrictAlong r).transport T.inverse
  have ev := RestrictAction.exact r et
  have tv := transitive_of_reachable k ev ((t.restrictAlong r).reachable ev)
  exact ⟨inferInstance,tv.transport T.inverse,v.exists_nonzero,⟨v⟩⟩

/-- The dual of Rex_B(N,W) under precomposition by the first dual
is the second dual. This keeps the chosen model of the latter. -/
theorem precomposition_model (a : DualModel k B W Q) (e : (H) ≌ U) [e.functor.Linear k]
    (en : IsExactModuleAction B N)
    (nn : ∃ n : N, ¬ IsZero n) (ew : IsExactModuleAction B W) :
    letI := b.monoidal
    letI := RightExactModuleFunctor.abelian k B N W
    letI := RestrictAction.action (F) (H)
    letI := LinearAction.along Zᴹᵒᵖ e.symm
    ∃ hlin : LinearModuleCategory Zᴹᵒᵖ U k,
      letI := hlin
      TransitiveAction Zᴹᵒᵖ U ∧ (∃ h : U, ¬ IsZero h) ∧
      Nonempty (DualModel k Zᴹᵒᵖ U Q) := by
  let := b.monoidal
  let := b.additive
  let := b.linear
  let d := reverseFiniteMultitensorOfExact k en
  let : Abelian (D₀) := d.abelian
  let : Linear k (D₀) := d.linear
  let : (F).IsEquivalence := (reversedEquivalence b.equiv).isEquivalence_functor
  let : (F).Additive := Functor.additive_of_preserves_binary_products _
  let : (F).Linear k := by
    constructor
    intro X Y f r
    exact Quiver.Hom.unmop_inj (b.equiv.functor.map_smul r f.unmop)
  let := RestrictAction.action (F) (H)
  let := LinearAction.along Zᴹᵒᵖ e.symm
  obtain ⟨lin,tr,nz,⟨v⟩⟩ := precomposition_transport (F) (witness a) e en nn ew
  refine ⟨lin,tr,nz,?_⟩
  let i := (mopMopEquivalence Q).symm
  let : i.functor.Monoidal := (mopMopEquivalence Q).inverseMonoidal
  let : i.functor.Linear k := { map_smul _ _ := rfl }
  let : i.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨⟨i.trans v.equiv, inferInstanceAs (i.functor ⋙ v.equiv.functor).Monoidal,
    inferInstanceAs (i.functor ⋙ v.equiv.functor).Additive,
    inferInstanceAs ((i.functor ⋙ v.equiv.functor).Linear k)⟩⟩

open FiniteFactorization

/-- The resulting statement for all extensions of the first reverse dual
with respect to this mixed module. The quotient remains unchanged. -/
def Factors (k : Type v) [Field k] [IsAlgClosed k] (K U Q : Type*) [Category.{v} K] [Category.{v} U]
    [Category.{v} Q] [FiniteTensorCategory k K] [Abelian U] [Linear k U]
    [FiniteAbelianCategory k U] [MonoidalLeftAction K U] [FiniteTensorCategory k Q] : Prop :=
  ∃ lin : LinearModuleCategory K U k,
    letI := lin
    ∃ d : DualModel k K U Q,
    ∀ {C V : Type (v+1)} [Category.{v} C] [Category.{v} V] [FiniteTensorCategory k C]
    [Abelian V] [Linear k V] [FiniteAbelianCategory k V]
    {T : DeligneTensorProduct.{v,v+1} k C U V} (X : Extension K T),
    ∃ Y : Diagram k Cᴹᵒᵖ Q,
      Extension.IsForward d (TensorExactSequence.Ordinary.rightModel k C) X Y ∧
      AreCategoricallyMoritaEquivalent.{v+1,v} k X.middle Y.swapTensor.middle

/-- The same two target models work in the duality formula and in
the exact factorization of the Morita partner of an extension. -/
theorem precomposition_factors [IsAlgClosed k] (a : DualModel k B W Q)
    (e : (H) ≌ U) [e.functor.Linear k] (en : IsExactModuleAction B N)
    (nn : ∃ n : N, ¬ IsZero n) (ew : IsExactModuleAction B W) :
    letI := b.monoidal
    letI := RightExactModuleFunctor.abelian k B N W
    letI := RestrictAction.action (F) (H)
    letI := LinearAction.along Zᴹᵒᵖ e.symm
    Factors k Zᴹᵒᵖ U Q := by
  let := b.monoidal
  let := RightExactModuleFunctor.abelian k B N W
  let := RestrictAction.action (F) (H)
  let := LinearAction.along Zᴹᵒᵖ e.symm
  obtain ⟨lin,tr,nz,⟨d⟩⟩ := b.precomposition_model a e en nn ew
  refine ⟨lin,d,?_⟩
  intro C V _ _ _ _ _ _ T X
  let c := TensorExactSequence.Ordinary.rightModel k C
  obtain ⟨Y,h⟩ := Extension.exists_forward d c X tr nz
  exact ⟨Y,h,(Extension.IsForward.partners d X tr Y h).2⟩

end CatLib.RelativeSequence.DualModel
