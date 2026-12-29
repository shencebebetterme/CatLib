/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:46:50 +08:00
-/
module

public import CatLib.TensorCategory.Center.InductionInvariance
public import CatLib.TensorCategory.Center.InductionInjectivity

/-! # Picard classes of a finite braided tensor category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open FusionCenter DualModuleCategory BraidedAutEquivClass
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false

attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C]

/-- A finite exact indecomposable module with invertible induction.
Either induction test is sufficient by `DualModuleCategory.inductions_iff`. -/
structure PicardModule where
  carrier : Type (max u v)
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [action : MonoidalLeftAction C carrier]
  [linearAction : LinearModuleCategory C carrier k]
  [finite : FiniteAbelianCategory k carrier]
  exactAction : IsExactModuleAction C carrier
  indecomposable : IsIndecomposableModuleCategory k C carrier
  invertible : (reverseBraided (A := C) ⋙ centerAction C carrier k ⋙
    Center.forget (DualModuleCategory C carrier k)).IsEquivalence

attribute [instance] PicardModule.category PicardModule.abelian PicardModule.linear
  PicardModule.action PicardModule.linearAction PicardModule.finite

/-- Only equivalence of C-modules is used to identify representatives. -/
def PicardModule.equivalence : Setoid (PicardModule k C) where
  r M N := Nonempty (ModuleEquivalence C M.carrier N.carrier)
  iseqv := {
    refl M := ⟨ModuleEquivalence.refl C M.carrier⟩
    symm := fun ⟨e⟩ => ⟨e.inverse⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

/-- Equivalence classes of invertible modules in the induction presentation. -/
abbrev PicardClasses := Quotient (PicardModule.equivalence k C)

namespace PicardModule
variable {k C}

/-- Transport normalized by negative induction. -/
def symmetry (M : PicardModule k C) : trivialOn k (Center.ofBraided C) :=
  inductionStabilizer k M.invertible

variable [IsAlgClosed k]

theorem symmetry_eq_iff (M N : PicardModule k C) :
    M.symmetry = N.symmetry ↔ Nonempty (ModuleEquivalence C M.carrier N.carrier) :=
  ⟨moduleEquivalence_of_stabilizer M.invertible N.invertible M.exactAction N.exactAction
    M.indecomposable N.indecomposable,fun ⟨e⟩ =>
    stabilizer_of_moduleEquivalence M.invertible N.invertible e⟩

theorem symmetry_surjective :
    Function.Surjective (symmetry (k := k) (C := C)) := by
  intro g
  obtain ⟨M,c,a,l,b,lin,fin,ex,ind,n,_,e,_⟩ := realize_stabilizer g
  exact ⟨⟨M,ex,ind,n⟩,e⟩

end PicardModule

namespace PicardClasses
variable [IsAlgClosed k]

/-- Davydov–Nikshych, Theorem 4.3, underlying bijection. The quotient is
by module equivalence, independently of the target symmetry group. -/
def stabilizerEquiv : PicardClasses k C ≃ trivialOn k (Center.ofBraided C) := by
  let f : PicardClasses k C → trivialOn k (Center.ofBraided C) :=
    Quotient.lift PicardModule.symmetry fun M N e => (M.symmetry_eq_iff N).mpr e
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · exact fun x y => Quotient.inductionOn₂ x y fun M N e =>
      Quotient.sound ((M.symmetry_eq_iff N).mp e)
  · intro g
    obtain ⟨M,e⟩ := PicardModule.symmetry_surjective g
    exact ⟨Quotient.mk _ M,e⟩

@[simp] theorem stabilizerEquiv_mk (M : PicardModule k C) :
    stabilizerEquiv k C (Quotient.mk _ M) = M.symmetry := rfl

/-- The boundary of a module class, obtained by restriction. -/
def boundary (m : PicardClasses k C) : BraidedAutEquivClass k C :=
  restrictionHom k C (stabilizerEquiv k C m)

variable {B : Type*} [Category* B] [Abelian B] [Linear k B]
    {T : DeligneTensorProduct.{v,max u v} k C C B}

/-- Corollary 4.6, underlying bijection, for factorizable finite tensor categories. -/
def boundaryEquiv (h : IsFactorizable k C T) : PicardClasses k C ≃ BraidedAutEquivClass k C :=
  (stabilizerEquiv k C).trans (factorizableRestriction h).toEquiv

@[simp] theorem boundaryEquiv_apply (h : IsFactorizable k C T) (m : PicardClasses k C) :
    boundaryEquiv k C h m = boundary k C m := rfl

end PicardClasses

end CatLib
