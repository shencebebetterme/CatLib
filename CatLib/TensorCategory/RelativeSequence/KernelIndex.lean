/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:14:48 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.MoritaClasses
public import CatLib.TensorCategory.Module.MoritaWitness
public import CatLib.TensorCategory.Module.MoritaReflection
public import CatLib.TensorCategory.Module.PostcomposeEquivalence

/-! # Indexing extensions by equivalence classes of exact modules -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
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
/-- A nonzero exact indecomposable module in the chosen universe. -/
structure KernelModule (k : Type v) [Field k] (A : Type v) [Category.{v} A]
    [FiniteTensorCategory k A] where
  carrier : Type (v+1)
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [finite : FiniteAbelianCategory k carrier]
  [action : MonoidalLeftAction A carrier]
  [linearAction : LinearModuleCategory A carrier k]
  transitive : TransitiveAction A carrier
  nonzero : ∃ m : carrier, ¬ IsZero m

attribute [instance] KernelModule.category KernelModule.abelian KernelModule.linear
  KernelModule.finite KernelModule.action KernelModule.linearAction

namespace KernelModule
variable {k : Type v} [Field k] {A : Type v} [Category.{v} A] [FiniteTensorCategory k A]
    (M : KernelModule k A)

def setoid (k : Type v) [Field k] (A : Type v) [Category.{v} A] [FiniteTensorCategory k A] :
    Setoid (KernelModule k A) where
  r P Q := Nonempty (ModuleEquivalence A P.carrier Q.carrier)
  iseqv := {
    refl := fun P => ⟨ModuleEquivalence.refl A P.carrier⟩
    symm := fun ⟨t⟩ => ⟨t.inverse⟩
    trans := fun ⟨t⟩ ⟨u⟩ => ⟨t.trans u⟩ }

abbrev Index (k : Type v) [Field k] (A : Type v) [Category.{v} A] [FiniteTensorCategory k A] :=
  Quotient (setoid k A)

def classOf : Index k A := Quotient.mk (setoid k A) M

theorem class_eq (N : KernelModule k A) :
    M.classOf = N.classOf ↔ Nonempty (ModuleEquivalence A M.carrier N.carrier) :=
  by
    let := setoid k A
    change Quotient.mk (setoid k A) M = Quotient.mk (setoid k A) N ↔ M ≈ N
    exact ⟨Quotient.exact,Quotient.sound⟩

theorem exact [IsAlgClosed k] : IsExactModuleAction A M.carrier := ModuleWeight.exact k M.transitive

variable [IsAlgClosed k] (C : Type v) [Category.{v} C] [FiniteTensorCategory k C]

/-- Any chosen realization of the target C ⊠ M. -/
structure Product where
  carrier : Type (v+1)
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [finite : FiniteAbelianCategory k carrier]
  tensor : DeligneTensorProduct.{v,v+1} k C M.carrier carrier

attribute [instance] Product.category Product.abelian Product.linear Product.finite

def product : M.Product C := by
  let h := exists_finiteAbelianDeligne.{v,v+1} k C M.carrier
  exact Classical.choice (show Nonempty (M.Product C) by
    obtain ⟨W,_,_,_,_,⟨T⟩⟩ := h
    exact ⟨{carrier := W, tensor := T}⟩)

/-- The disjoint union in Etingof–Gelaki §4.2, taking one representative
per equivalence class. -/
abbrev Total (k : Type v) [Field k] [IsAlgClosed k] (C A : Type v)
    [Category.{v} C] [Category.{v} A] [FiniteTensorCategory k C] [FiniteTensorCategory k A] :=
  Σ i : Index k A, ExtensionClasses A (i.out.product C).tensor

end KernelModule

end CatLib.RelativeSequence
