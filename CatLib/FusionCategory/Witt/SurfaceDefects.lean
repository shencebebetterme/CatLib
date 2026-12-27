/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:27:02 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.FusionCategory.Witt.CenterPositivity
public import CatLib.FusionCategory.Witt.ProductPositivity
public import CatLib.FusionCategory.Witt.DeligneProduct

/-! # Folded products and the Witt criterion for surface defects

Folding a surface defect between two modular theories gives a Lagrangian
algebra in a product of the first category and the reverse of the second.
The criterion applies to any realization of the product. For pseudo-unitary
inputs, the base of the common center can be given a spherical structure.

See Davydov, Müger, Nikshych and Ostrik, *The Witt group of non-degenerate
braided fusion categories*, §5. The spherical refinement follows the statement
of quantum-topology 4934c65, R1511, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}

/-- Witt equality detects a Lagrangian on every folded product. -/
theorem Product.hasLagrangian_iff_class_eq (p : Product X Y.reverse Z) :
    HasLagrangian Z ↔ classOf X = classOf Y := by
  rw [← class_eq_zero_iff_hasLagrangian, ← p.add, reverse_class, ← sub_eq_add_neg,
    sub_eq_zero]

end

variable {X Y Z : Model ℂ}

/-- For pseudo-unitary factors, Witt equivalence has a pseudo-unitary
common-center witness. No twist compatibility is needed on the embeddings. -/
theorem class_eq_iff_pseudoUnitary_commonCenter
    (hx : IsPseudoUnitary X.C) (hy : IsPseudoUnitary Y.C) :
    classOf X = classOf Y ↔
      ∃ (B : Type 1) (_ : Category.{0} B) (_ : FusionCategory ℂ B),
        IsPseudoUnitary B ∧ Nonempty (Product X Y.reverse (center ℂ B)) := by
  rw [class_eq_iff_commonCenter]
  constructor
  · rintro ⟨B,c,f,⟨p⟩⟩
    exact ⟨B,c,f,(pseudoUnitary_center_iff B).mp (p.pseudoUnitary hx hy),⟨p⟩⟩
  · rintro ⟨B,c,f,_,h⟩
    exact ⟨B,c,f,h⟩

/-- The spherical form of the defect criterion. The positivity assumption
is intrinsic to the two factors. The spherical structure is constructed
on a fusion category whose center realizes the specified product. -/
theorem Product.hasLagrangian_iff_sphericalCenter (p : Product X Y.reverse Z)
    (hx : IsPseudoUnitary X.C) (hy : IsPseudoUnitary Y.C) :
    HasLagrangian Z ↔
      ∃ (B : Type 1) (_ : Category.{0} B) (_ : FusionCategory ℂ B) (q : PivotalStructure B),
        q.IsSpherical ∧ Nonempty (LinearBraidedEquivalence ℂ Z.C (Center B)) := by
  constructor
  · intro h
    obtain ⟨B,c,f,hb,⟨w⟩⟩ := (class_eq_iff_pseudoUnitary_commonCenter hx hy).mp
      (p.hasLagrangian_iff_class_eq.mp h)
    let := SimpleClass.fintype ℂ B
    obtain ⟨q,hq,_⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary hb
    exact ⟨B,c,f,q,hq,⟨p.equivalence.symm.trans w.equivalence⟩⟩
  · rintro ⟨B,c,f,_,_,e⟩
    exact (isCenter_iff_hasLagrangian Z).mp ⟨B,c,f,e⟩

/-- For a supplied braided Deligne functor on the folded pair, the Witt
criterion holds without positivity. Positive ribbons give the additional
spherical-center characterization. The canonical product is supplied by
`Model.tensorProduct`. -/
theorem surfaceDefects_of_deligne (T : X.C × Y.reverse.C ⥤ Z.C) [T.Monoidal]
    (h : TensorCategory.IsDeligneProduct ℂ T) (hb : TensorCategory.IsProdBraided T) :
    (HasLagrangian Z ↔ classOf X = classOf Y) ∧
      ∀ {r : RibbonStructure X.C} {s : RibbonStructure Y.C},
        PositiveRibbon r → PositiveRibbon s →
        (HasLagrangian Z ↔
          ∃ (B : Type 1) (_ : Category.{0} B) (_ : FusionCategory ℂ B) (q : PivotalStructure B),
            q.IsSpherical ∧ Nonempty (LinearBraidedEquivalence ℂ Z.C (Center B))) := by
  let p : Product X Y.reverse Z := Product.ofDeligne T h hb
  exact ⟨p.hasLagrangian_iff_class_eq, fun {r s} hr hs =>
    p.hasLagrangian_iff_sphericalCenter (pseudoUnitary_iff_positiveRibbon.mpr ⟨r,hr⟩)
      (pseudoUnitary_iff_positiveRibbon.mpr ⟨s,hs⟩)⟩

end CatLib.Witt
