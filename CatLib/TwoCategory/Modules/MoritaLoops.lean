/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:10:01 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Regular
public import CatLib.TwoCategory.StateSum.Pivotal.LoopRestriction
public import CatLib.FusionCategory.Deligne.Factors
public import CatLib.FusionCategory.Center.Fusion
import CatLib.FusionCategory.Center.MoritaCriterion
import CatLib.FusionCategory.Grading.CenterTowers
import CatLib.TensorCategory.Module.MoritaEndComparison

/-! # Morita partners as categories of loops

A categorical Morita witness for fusion categories `C,D` is an object
of `ModCat k C` whose category of loops is tensor equivalent to `D`.
Consequently a compatible planar pivotal structure on this bicategory
induces a pivot on every Morita partner. For `ModCat k (Center C)` this
applies to the enveloping category and hence to `C` itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory MonoidalCategory StateSum DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
universe v u w

section Morita
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FusionCategory k C]
    {D : Type*} [Category* D] [FusionCategory k D]

/-- Realize a Morita partner `D` as the monoidal category of loops of a
finite semisimple module over `C`, using diagrammatic composition. -/
theorem exists_loop_equivalence (h : AreCategoricallyMoritaEquivalent.{w,v} k C D) :
    ∃ (M : ModCat.{v,w} k C) (e : D ≌ EndMonoidal M), Nonempty e.functor.Monoidal := by
  obtain ⟨M,_,_,_,_,_,exactM,⟨t⟩⟩ := h
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (m : M) : (MonoidalLeftAction.actionRight C m).Additive :=
    Functor.additive_of_preserves_binary_products _
  let := t.finiteAbelian exactM
  exact ⟨of k C M (exactM.semisimple k), t.endEquivalence,
    ⟨inferInstanceAs t.endEquivalence.functor.Monoidal⟩⟩

/-- Every Morita partner inherits a pivot from a compatible planar structure
on the bicategory of modules, or any biequivalent presentation. -/
theorem pivotal_of_morita (h : AreCategoricallyMoritaEquivalent.{w,v} k C D)
    {B : Type*} [Bicategory B] (e : Biequivalence (ModCat.{v,w} k C) B)
    {P : Planar B} (c : Compatible P) : AdmitsPivotalStructure D := by
  obtain ⟨M,a,⟨_⟩⟩ := exists_loop_equivalence h
  exact c.pivotal_of_biequivalence e a.functor

end Morita

attribute [local instance] FusionCategory.center FusionCenter.centerRigid
    FusionCategory.reverseTensor fusionProductCategory
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

/-- The double center comparison identifies `C ⊠ Cᴹᵒᵖ` as a Morita partner
of `Center C` in the same universes as the original fusion category. -/
theorem center_morita_enveloping :
    AreCategoricallyMoritaEquivalent.{u+1,u} k (Center C) (FusionProduct k C Cᴹᵒᵖ) :=
  categoricallyMoritaEquivalent_iff_equivalentCenters.mpr
    (HaveEquivalentCenters.refl k C).centerProduct

/-- A compatible planar pivotal structure on any presentation of
`ModCat k (Center C)` forces `C` to admit a pivotal structure. -/
theorem pivotal_of_center_biequivalence {B : Type*} [Bicategory B]
    (e : Biequivalence (ModCat.{u,u+1} k (Center C)) B)
    {P : Planar B} (c : Compatible P) : AdmitsPivotalStructure C := by
  obtain ⟨p⟩ := pivotal_of_morita (center_morita_enveloping k C) e c
  let := (leftFullyFaithful k C Cᴹᵒᵖ).faithful
  let := (leftFullyFaithful k C Cᴹᵒᵖ).full
  exact ⟨p.restrict (leftFactor k C Cᴹᵒᵖ)⟩

/-- In particular this applies to the concrete bicategory of modules. -/
theorem pivotal_of_center {P : Planar (ModCat.{u,u+1} k (Center C))}
    (c : Compatible P) : AdmitsPivotalStructure C :=
  pivotal_of_center_biequivalence k C ⟨Pseudofunctor.id _, inferInstance⟩ c

/-- The obstruction in Chen, Corollary 3.1. A nonpivotal fusion category
obstructs planar pivotality of modules over its center. -/
theorem no_planar_center (h : ¬ AdmitsPivotalStructure C) :
    ¬ ∃ P : Planar (ModCat.{u,u+1} k (Center C)), Nonempty (Compatible P) := by
  rintro ⟨P,⟨c⟩⟩
  exact h (pivotal_of_center k C c)

end CatLib.TwoCategory.ModCat
