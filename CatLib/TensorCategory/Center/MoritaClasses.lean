/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:21:51 +08:00
-/
module

public import CatLib.TensorCategory.Center.TranslationEquivalence

/-! # Equivalence classes of exact Morita bimodules and equivalences of centers -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open MonoidallyIsomorphic
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
    (D : Type*) [Category* D] [FiniteTensorCategory k D]

/-- A finite exact module with a specified right action identifying
the tensor reverse of D with its module dual. -/
structure MoritaModule where
  carrier : Type (max u v)
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [action : MonoidalLeftAction C carrier]
  [linearAction : LinearModuleCategory C carrier k]
  [finite : FiniteAbelianCategory k carrier]
  exactAction : IsExactModuleAction C carrier
  dual : MoritaDualEquivalence (C := C) (D := D) k carrier

attribute [instance] MoritaModule.category MoritaModule.abelian MoritaModule.linear
  MoritaModule.action MoritaModule.linearAction MoritaModule.finite

instance MoritaModule.right (M : MoritaModule k C D) : MonoidalRightAction D M.carrier :=
  M.dual.rightAction

instance MoritaModule.bimodule (M : MoritaModule k C D) : BimoduleCategory C D M.carrier :=
  M.dual.bimoduleCategory

/-- Equivalence for both actions, with coherent unit and counit. -/
def MoritaModule.equivalence : Setoid (MoritaModule k C D) where
  r M N := Nonempty (BimoduleCategoryEquivalence C D M.carrier N.carrier)
  iseqv := {
    refl M := ⟨BimoduleCategoryEquivalence.refl C D M.carrier⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

/-- Classes are defined without using the center. -/
def MoritaClasses := Quotient (MoritaModule.equivalence k C D)

namespace MoritaModule
variable {k C D}
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight

def transport (M : MoritaModule k C D) := M.dual.selected

def transportClass (M : MoritaModule k C D) :
    Quotient (LinearBraidedEquivalence.setoid (k := k) (C := Center C) (D := Center D)) :=
  Quotient.mk _ M.transport

theorem transport_congr (M N : MoritaModule k C D)
    (a : BimoduleCategoryEquivalence C D M.carrier N.carrier) :
    M.transport.Isomorphic N.transport := by
  obtain ⟨h⟩ := N.dual.selected_translation
  exact (M.dual.selected_iff N.transport).mpr
    ⟨h.pull a.functor a.toEquivalence.fullyFaithfulFunctor⟩

variable [IsAlgClosed k]

theorem transport_injective (M N : MoritaModule k C D)
    (w : M.transport.Isomorphic N.transport) :
    Nonempty (BimoduleCategoryEquivalence C D M.carrier N.carrier) := by
  obtain ⟨p⟩ := (M.dual.selected_iff N.transport).mp w
  exact CentralEnd.equivalent_of_center M.dual N.dual M.exactAction N.exactAction
    (N.transport.equiv.functor ⋙ CenterOpposite.functor D)
    (M.dual.comparison_of_translation p) N.dual.selected_comparison

theorem transport_eq_iff (M N : MoritaModule k C D) :
    M.transportClass = N.transportClass ↔
      Nonempty (BimoduleCategoryEquivalence C D M.carrier N.carrier) :=
  ⟨fun h => M.transport_injective N (Quotient.exact h),
   fun ⟨a⟩ => Quotient.sound (M.transport_congr N a)⟩

theorem transport_surjective (E : LinearBraidedEquivalence k (Center C) (Center D)) :
    ∃ M : MoritaModule k C D, M.transport.Isomorphic E := by
  obtain ⟨M,c,a,l,b,lin,fin,ex,_,e,h⟩ := CentralEnd.realize_translation E
  exact ⟨⟨M,ex,e⟩,(e.selected_iff E).mpr h⟩
end MoritaModule

namespace MoritaClasses
variable [IsAlgClosed k]

/-- The center correspondence, including different source and target
categories and without semisimplicity or a choice of balancing. -/
def centerEquiv : MoritaClasses k C D ≃
    Quotient (LinearBraidedEquivalence.setoid (k := k) (C := Center C) (D := Center D)) := by
  let f : MoritaClasses k C D → _ := Quotient.lift MoritaModule.transportClass
    (s := MoritaModule.equivalence k C D) fun M N e => (M.transport_eq_iff N).mpr e
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · exact fun x y => Quotient.inductionOn₂ x y fun M N e =>
      Quotient.sound ((M.transport_eq_iff N).mp e)
  · intro g
    refine Quotient.inductionOn g (fun E => ?_)
    obtain ⟨M,e⟩ := MoritaModule.transport_surjective E
    exact ⟨Quotient.mk _ M,Quotient.sound e⟩

@[simp] theorem centerEquiv_mk (M : MoritaModule k C D) :
    centerEquiv k C D (Quotient.mk _ M) = M.transportClass := rfl
end MoritaClasses
end CatLib
