/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:55:26 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Properties

/-! # Exact factorizations with two fixed tensor embeddings -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type v) [Field k] (C A : Type*) [Category.{v} A] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]

/-- A representative of ExFac(C,A) with both embeddings specified. -/
structure Diagram where
  middle : Type (v+1)
  [category : Category.{v} middle]
  [tensor : FiniteTensorCategory k middle]
  first : A ⥤ middle
  [firstMonoidal : first.Monoidal]
  [firstAdditive : first.Additive]
  [firstTensor : IsTensorFunctor k first]
  [firstFull : first.Full]
  second : C ⥤ middle
  [secondMonoidal : second.Monoidal]
  [secondAdditive : second.Additive]
  [secondTensor : IsTensorFunctor k second]
  [secondFull : second.Full]
  exact : Exact (k := k) first second

attribute [instance] Diagram.category Diagram.tensor Diagram.firstMonoidal Diagram.firstAdditive
  Diagram.firstTensor Diagram.firstFull Diagram.secondMonoidal Diagram.secondAdditive
  Diagram.secondTensor Diagram.secondFull

variable {k C A}

/-- Equivalence fixes the two endpoints, including their tensor functors. -/
def Diagram.Equivalent (X Y : Diagram k C A) : Prop :=
  ∃ (H : X.middle ⥤ Y.middle) (_ : H.Monoidal) (_ : H.Linear k) (_ : H.IsEquivalence)
    (a : X.first ⋙ H ≅ Y.first) (b : X.second ⋙ H ≅ Y.second),
    a.hom.IsMonoidal ∧ b.hom.IsMonoidal

/-- Basak–Gelaki §5, with the factor order of the printed definition. -/
abbrev ExFac (k : Type v) [Field k] (C A : Type*) [Category.{v} A] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C] :=
  Quot (Diagram.Equivalent (k := k) (C := C) (A := A))

variable [IsAlgClosed k]

def Diagram.reverse (X : Diagram k C A) : Diagram k A C where
  middle := X.middle
  first := X.second
  second := X.first
  exact := X.exact.reverse

theorem Diagram.Equivalent.reverse {X Y : Diagram k C A} (h : X.Equivalent Y) :
    X.reverse.Equivalent Y.reverse := by
  obtain ⟨H,mon,lin,eq,a,b,ha,hb⟩ := h
  exact ⟨H,mon,lin,eq,b,a,hb,ha⟩

/-- Remark 3.10 identifies the two orders even on classes with both
embeddings fixed. -/
def reverseClasses : ExFac k C A ≃ ExFac k A C where
  toFun := Quot.map Diagram.reverse (fun _ _ h => h.reverse)
  invFun := Quot.map Diagram.reverse (fun _ _ h => h.reverse)
  left_inv := by rintro ⟨x⟩; rfl
  right_inv := by rintro ⟨x⟩; rfl

end CatLib.FiniteFactorization
