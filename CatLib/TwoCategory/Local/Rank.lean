/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:49:12 +08:00
-/
module

public import CatLib.TwoCategory.Local.Simple
public import CatLib.TwoCategory.Local.Loops
public import CatLib.Modular.MugerNondegeneracy

/-! # The rank-one loop test for Lagrangian algebras in 2Vect

The loop category of the regular local module has one simple class
precisely when the braided fusion category is nondegenerate. This
computes the loop obstruction in Décoppet–Xu, Example 3.3.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u) [Category.{v} C] [MultifusionCategory k C] [BraidedCategory C]

/-- Classify simple local endofunctors by transparent simple objects. -/
def simpleLoops : SimpleClass (regular k C ⟶ regular k C) ≃
    {i : SimpleClass C // braidedCentralizer (⊤ : ObjectProperty C) i.rep} := by
  let R := regular k C
  let E := (ModCat.regularHom (ModCat.regular k C)).functor
  let (i : SimpleClass (R ⟶ R)) : Simple i.rep.obj :=
    (simple_iff R R _).mp inferInstance
  let (i : SimpleClass (R ⟶ R)) : Simple (E.obj i.rep.obj) := simple_obj E _
  let label (i : SimpleClass (R ⟶ R)) := SimpleClass.of (E.obj i.rep.obj)
  have tr (i : SimpleClass (R ⟶ R)) :
      braidedCentralizer (⊤ : ObjectProperty C) (label i).rep :=
    (braidedCentralizer (⊤ : ObjectProperty C)).prop_of_iso
      (SimpleClass.repOfIso (E.obj i.rep.obj)).symm
      ((regular_transparent_iff k C _).mp (R.transparent_eval i.rep))
  apply Equiv.ofBijective (fun i => ⟨label i, tr i⟩)
  constructor
  · intro i j h
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (congrArg Subtype.val h : label i = label j)
    simpa using (SimpleClass.of_eq_iff (X := i.rep) (Y := j.rep)).mpr
      ⟨ObjectProperty.isoMk _ (E.preimageIso e)⟩
  · rintro ⟨i,hi⟩
    let T : R ⟶ R := (translation k C).obj ⟨i.rep, hi⟩
    let a : E.obj T.obj ≅ i.rep := λ_ i.rep
    let : Simple (E.obj T.obj) := Simple.of_iso a
    let : Simple T := (simple_iff R R _).mpr (E.simple_of_simple_obj _)
    refine ⟨SimpleClass.of T, Subtype.ext ?_⟩
    let e := (preserves R R).ι.mapIso (SimpleClass.repOfIso T)
    change label (SimpleClass.of T) = i
    refine Eq.trans ?_ i.of_rep
    exact SimpleClass.of_eq_iff.mpr ⟨E.mapIso e ≪≫ a⟩

section Fusion

variable (D : Type u) [Category.{v} D] [BraidedFusionCategory k D]

/-- A rank-one test involving the actual simple classes of local functors. -/
theorem rankOne_iff :
    Subsingleton (SimpleClass (regular k D ⟶ regular k D)) ↔ IsMugerNondegenerate D := by
  let e := simpleLoops k D
  rw [isMugerNondegenerate_iff k]
  constructor
  · intro h i hi
    let x := e.symm ⟨i, (transparent_iff_simple k _).mpr hi⟩
    let y := e.symm ⟨fusionUnitClass k, (centralizerClasses k ⊤).unit⟩
    simpa [x,y] using congrArg (fun z => (e z).val) (Subsingleton.elim x y)
  · intro h
    constructor
    intro i j
    exact e.injective (Subtype.ext ((h _ ((transparent_iff_simple k _).mp (e i).property)).trans
      (h _ ((transparent_iff_simple k _).mp (e j).property)).symm))

end Fusion

end CatLib.TwoCategory.TwoVect.BraidedModCat
