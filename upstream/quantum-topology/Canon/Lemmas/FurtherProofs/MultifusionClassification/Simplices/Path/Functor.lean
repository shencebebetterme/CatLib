/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The projections of the linear Gray category of squares are natural.
-/
public import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FunctorWords
public import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Second

@[expose] public section
/-! # The squares between points as a functor -/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PathObj
open GrayCategories (functor_ext cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type} {D D' D'' : LinearGrayCat.{w, u} k ι} {t : ι}
  {p : ∀ i, D.hom i t} {p' : ∀ i, D'.hom i t} {p'' : ∀ i, D''.hom i t} {i j l m : ι}

/-- The strict functor that forgets squares. -/
def pathGrayFst : pathGray D p ⟶ D where
  obj _ _ := PathObj.fst
  fn _ _ := fstFun
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := HEq.rfl
  fn_right _ _ _ := HEq.rfl
  fn_interchange _ _ := HEq.rfl

end FurtherProofs.MultifusionClassification
