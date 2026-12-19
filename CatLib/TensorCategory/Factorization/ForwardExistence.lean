/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:25:19 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ForwardDiagram

/-! # Existence of the forward factorization with its two prescribed arrows -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.Extension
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
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
variable {k : Type v} [Field k] {A C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

variable [LinearModuleCategory A M k]
    {Q D : Type*} [Category.{v} Q] [Category.{v} D]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k D]
    (a : DualModel k A M Q) (c : DualModel k C C D)
    (X : Extension A T)

open FiniteFactorization
set_option quotPrecheck false
local notation "I" => markedSlice (i := X.inclusion) (T := T) X.marking
local notation "R" => ExtensionLift.orbit X.inclusion (I)
local notation "L" => ExtensionLift.lift X.inclusion (I)
local notation "V" => ModuleFunctor.regularDualEquivalence k C
local notation "Z₀" => c.equiv.functor ⋙ (V).inverse ⋙ doubleDualAction k Cᴹᵒᵖ N

variable [IsAlgClosed k]

/-- The two arrows can be prescribed up to monoidal isomorphism, in
any model of the middle dual. The order is that of ExFac(D,Q). -/
theorem forward_model (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    letI := rightAction T
    letI := additive T
    letI := ExteriorRight.linear T
    letI := X.linear
    letI := RestrictAction.action X.quotient N
    letI := RestrictAction.linear_of_endofunctors X.quotient
    ∀ {E : Type (v+1)} [Category.{v} E] [FiniteTensorCategory k E]
      (_ : DualModel k X.middle N E),
      ∃ Z : Diagram k D Q, IsForward a c X Z ∧ Z.middle = E := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  intro E _ _ b
  let := a.monoidal
  let := c.monoidal
  let := b.monoidal
  let : (V).inverse.Monoidal := (V).inverseMonoidal
  let : b.equiv.inverse.Monoidal := b.equiv.inverseMonoidal
  let : b.equiv.counitIso.hom.IsMonoidal := inferInstanceAs b.equiv.counit.IsMonoidal
  let r : (R).IsEquivalence := slice_equivalence a c X ta nz b
  let U := (Z₀) ⋙ dualTensorFunctor k X.quotient N
  let W := a.equiv.functor ⋙ (L)
  let j := U ⋙ b.equiv.inverse
  let q := W ⋙ b.equiv.inverse
  let t : j ⋙ b.equiv.functor ≅ U := Functor.isoWhiskerLeft U b.equiv.counitIso
  let s : q ⋙ b.equiv.functor ≅ W := Functor.isoWhiskerLeft W b.equiv.counitIso
  let P := endTranslations X.quotient
  let y : P ⋙ ModuleFunctor.forget ⋙ (Functor.whiskeringLeft M N N).obj (slice T) ≅
      Functor.curry.obj T.tensor.obj := sliceIso T
  let z : j ⋙ b.equiv.functor ⋙ unmopFunctor _ ⋙ (rightExactModuleFunctor X.middle N N k).ι ≅
      c.base.functor ⋙ P := Functor.isoWhiskerRight t
        (unmopFunctor _ ⋙ (rightExactModuleFunctor X.middle N N k).ι)
  obtain ⟨m,hm⟩ := nz
  obtain ⟨m',_,_⟩ := (LocallyFinite.finite_length (k := k) m).exists_epi_simple hm
  obtain ⟨ja,jt,jf⟩ := tensor_of_translation c b P (ModuleWeight.exact k (X.transitive ta))
    (T := T) (m := m'.rep) j
    (Functor.isoWhiskerRight y ((CategoryTheory.evaluation M N).obj m'.rep)) z
  obtain ⟨V',_,_,_,_,⟨S⟩⟩ := exists_finiteAbelianDeligne.{v,v+1} k Q C
  obtain ⟨qa,qt,qf,h⟩ := marked_factors S a b c P (i := X.inclusion) (T := T)
    X.marking (ModuleWeight.exact k ta) y j (fun d => ⟨z.app d⟩) r q s
  let Z : Diagram k D Q := {
    middle := E
    first := q
    second := j
    exact := h.reverse }
  let s' := Functor.associator W b.equiv.inverse b.equiv.functor ≪≫
    Functor.isoWhiskerLeft W b.equiv.counitIso ≪≫ Functor.rightUnitor W
  let t' := Functor.associator U b.equiv.inverse b.equiv.functor ≪≫
    Functor.isoWhiskerLeft U b.equiv.counitIso ≪≫ Functor.rightUnitor U
  have sm : s'.hom.IsMonoidal := by
    simp only [s',Iso.trans_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  have tm : t'.hom.IsMonoidal := by
    simp only [t',Iso.trans_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  exact ⟨Z,⟨b,r,s',t',sm,tm⟩,rfl⟩

theorem exists_forward (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    ∃ Z : Diagram k D Q, IsForward a c X Z := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  have tb := X.transitive ta
  obtain ⟨m,hm⟩ := nz
  obtain ⟨_,_,_,b,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k tb) (tb.indecomposable k) ⟨_,slice_nonzero (T := T) hm⟩
  obtain ⟨Z,h,_⟩ := forward_model a c X ta ⟨m,hm⟩ b
  exact ⟨Z,h⟩

end CatLib.RelativeSequence.Extension
