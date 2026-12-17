/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:25:16 +08:00
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Coherence
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Yoneda
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Dependency audit for CatLib.TwoCategory

This client intentionally imports only Mathlib. The declarations are the
interfaces on which the higher categorical development depends.
-/
open CategoryTheory Bicategory

#check Bicategory
#check Bicategory.Strict
#check Pseudofunctor
#check StrictPseudofunctor
#check Pseudofunctor.StrongTrans
#check Pseudofunctor.StrongTrans.Modification
#check Bicategory.Equivalence.mkOfAdjointifyCounit
#check Bicategory.Equivalence.adj
#check Bicategory.Adjunction.comp
#check Pseudofunctor.mapAdjunction
#check Bicategory.mateEquiv
#check Bicategory.mateEquiv_vcomp
#check Bicategory.mateEquiv_hcomp
#check Bicategory.conjugateIsoEquiv
#check Bicategory.Opposite.op2
#check Bicategory.Prod.fst
#check Bicategory.Prod.swap
#check Bicategory.yoneda₀
#check Bicategory.yoneda
#check EndMonoidal
#check MonoidalSingleObj.endMonoidalStarFunctorEquivalence
#check FreeBicategory.normalizeEquiv

open Pseudofunctor StrongTrans
universe w v u
variable {B : Type u} [Bicategory.{w,v} B]

example : Bicategory (Bᵒᵖ ⥤ᵖ Cat.{w,v}) := inferInstance

example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (α_ f (𝟙 b) g).hom ≫ f ◁ (λ_ g).hom = (ρ_ f).hom ▷ g := by
  bicategory_coherence

example {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (t : g ⟶ h) :
    (α_ f (𝟙 b) g).hom ≫ f ◁ (λ_ g).hom ≫ f ◁ t =
    (ρ_ f).hom ▷ g ≫ f ◁ t := by
  bicategory_nf
  congr 1
  bicategory_coherence

example {a b : B} {f g : a ⟶ b} (t : f ⟶ g) :
    (λ_ f).hom ≫ t = (𝟙 a) ◁ t ≫ (λ_ g).hom := by
  bicategory
