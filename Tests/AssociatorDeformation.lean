/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:34:09 +08:00
-/
import CatLib.FusionCategory.Deformation.InfinitesimalAssociator

/-! A first-order pentagon on an arbitrary linear monoidal category. -/

noncomputable section

open CategoryTheory CatLib CatLib.DavydovYetter

variable (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

example : AssociatorDeformation C ≃ ThreeCocycles C k :=
  AssociatorDeformation.cocycleEquiv k

example : Quotient (AssociatorDeformation.gaugeSetoid (C := C) k) ≃ H3 C k :=
  AssociatorDeformation.classEquiv k

example [Subsingleton (H3 C k)] (x y : AssociatorDeformation C) :
    ∃ t : TwoCochain (𝟭 C), x.Intertwines y t :=
  AssociatorDeformation.rigidity_of_subsingleton_H3 k x y

#print axioms d₃_d₂
#print axioms AssociatorDeformation.variation_closed
#print axioms AssociatorDeformation.cocycleEquiv
#print axioms AssociatorDeformation.gaugeTensor_natural
#print axioms AssociatorDeformation.intertwines_iff
#print axioms AssociatorDeformation.classEquiv
#print axioms AssociatorDeformation.rigidity_of_subsingleton_H3
