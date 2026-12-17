/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:45:01 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Evaluation
public import CatLib.RepresentationTheory.OrientedBrauer.Rigidity
public import CatLib.RepresentationTheory.OrientedBrauer.WordUniqueness
public import CatLib.CategoryTheory.Linear.CompletedComparison
public import CatLib.Modular.PositiveTwist

/-! # Deligne's general linear interpolation category

In the oriented Brauer presentation take finite formal sums, then
split idempotents. The image of the positive strand has dimension t.
Every object of dimension t in a linear Karoubian symmetric tensor
category occurs as such an image, and an isomorphism between images
extends to a monoidal natural isomorphism. No faithfulness hypothesis
is imposed on these functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Idempotents Limits AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000

universe v
variable {k : Type v} [CommRing k] (t : k)

/-- EGNO 9.12.9, using the oriented Brauer presentation. -/
abbrev DeligneGL := Karoubi (Mat_ (Word t none))

/-- The image of the one positive strand, denoted [1,0] in EGNO. -/
def generator : DeligneGL t := (inclusion (Word t none)).obj (positive t none)

variable {t}
section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [Linear k C]

/-- The closed crossing computes the dimension without identifying
the endomorphisms of the unit with the coefficient ring. -/
def HasDimension (t : k) (X : C) : Prop :=
  ∃ (Y : C) (_ : ExactPairing X Y), crossingClosure X Y = t • 𝟙 (𝟙_ C)

theorem dimension_iff (X Y : C) [ExactPairing X Y] :
    HasDimension t X ↔ crossingClosure X Y = t • 𝟙 (𝟙_ C) := by
  refine ⟨?_,fun h => ⟨Y,inferInstance,h⟩⟩
  rintro ⟨Z,_,h⟩
  obtain ⟨j,hj,hj'⟩ := dualIso (Y := Y) (Y' := Z) (Iso.refl X)
  rw [← h, crossingClosure, crossingClosure, ← hj, Category.assoc,
    BraidedCategory.braiding_naturality_assoc, hj']

theorem dimension_positive (t : k) : HasDimension t (positive t none) :=
  ⟨negative t none,inferInstance,circle t none⟩

theorem HasDimension.map {D : Type*} [Category* D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] {X : C}
    (h : HasDimension t X) (F : C ⥤ D) [F.Braided] [F.Linear k] :
    HasDimension t (F.obj X) := by
  obtain ⟨Y,p,h⟩ := h
  refine ⟨F.obj Y,mapExactPairing F X Y,?_⟩
  rw [crossingClosure_map, h, F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Functor.Monoidal.ε_η]

theorem dimension_generator (t : k) : HasDimension t (generator t) :=
  (dimension_positive t).map (inclusion (Word t none))

end

variable {D : Type (v+1)} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [HasFiniteBiproducts D] [IsIdempotentComplete D]

/-- For the general linear presentation no form generator is present. -/
abbrev evaluateGL (X Y : D) [ExactPairing X Y] (h : crossingClosure X Y = t • 𝟙 (𝟙_ D)) :
    Word t none ⥤ D :=
  evaluate X Y (t := t) (σ := none) (fun h => False.elim (Bool.false_ne_true h)) h
    (fun h => False.elim (Bool.false_ne_true h))

/-- Evaluate on a chosen dual pair and extend to sums and summands. -/
def realize (X Y : D) [ExactPairing X Y] (h : crossingClosure X Y = t • 𝟙 (𝟙_ D)) :
    DeligneGL t ⥤ D :=
  complete (evaluateGL X Y h)

variable (X Y : D) [ExactPairing X Y] (h : crossingClosure X Y = t • 𝟙 (𝟙_ D))

instance : (realize X Y h).Additive := by unfold realize; infer_instance
instance : (realize X Y h).Linear k := by unfold realize; infer_instance
instance : (realize X Y h).Braided := completeBraided _

/-- Essential surjectivity of evaluation at [1,0]. -/
def realizeGenerator : (realize X Y h).obj (generator t) ≅ X :=
  (completeIso (evaluateGL X Y h)).app (positive t none)

omit [IsIdempotentComplete D] [MonoidalLinear k D] in
/-- Any isomorphism of the two images extends to a monoidal
isomorphism of the functors. -/
theorem iso_of_generator {F G : DeligneGL t ⥤ D}
    [F.Braided] [G.Braided] [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (i : F.obj (generator t) ≅ G.obj (generator t)) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ e.hom.app (generator t) = i.hom := by
  obtain ⟨a,ha,happ⟩ := iso_of_positive
    (F := inclusion (Word t none) ⋙ F) (G := inclusion (Word t none) ⋙ G) i
  obtain ⟨b,hb,h⟩ := extend_monoidal_iso (F := F) (G := G) a
  exact ⟨b,hb,(h _).trans happ⟩

end CatLib.OrientedBrauer
