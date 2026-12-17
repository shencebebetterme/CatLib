/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:48:39 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordPower
public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # The unit determined by the tensor comparison

At the tensor unit, an invertible tensorator gives an invertible multiplication
on F(𝟙). If F(𝟙) is isomorphic to the unit there is a unique isomorphism of
these multiplications. For a strong monoidal functor this is precisely its
unit comparison. This characterization avoids any auxiliary choice of a
scalar normalization and works for the explicit tensorators in §7.19.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
namespace CatLib.Radford

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {F G : C ⥤ C}

/-- The normalized unit of a tensorator, written with its inverse preserving
multiplication. Only the comparison at the pair of units appears. -/
def IsUnitComparison (a : Tensorator F) (u : 𝟙_ C ≅ F.obj (𝟙_ C)) : Prop :=
  (a (𝟙_ C) (𝟙_ C)).hom ≫ F.map (ρ_ (𝟙_ C)).hom ≫ u.inv =
    (u.inv ⊗ₘ u.inv) ≫ (ρ_ (𝟙_ C)).hom

/-- Existence and uniqueness only require F(𝟙) to be isomorphic to the unit. -/
theorem existsUnique_unit (a : Tensorator F) (w : 𝟙_ C ≅ F.obj (𝟙_ C)) :
    ∃! u : 𝟙_ C ≅ F.obj (𝟙_ C), IsUnitComparison a u := by
  let j := (leftUnitorNatIso C).symm ≪≫ (tensoringLeft C).mapIso w
  let : (tensorLeft (F.obj (𝟙_ C))).Full := Functor.Full.of_iso j
  let : (tensorLeft (F.obj (𝟙_ C))).Faithful := Functor.Faithful.of_iso j
  obtain ⟨v, hv, uniq⟩ := existsUnique_unit_comparison
    (a (𝟙_ C) (𝟙_ C) ≪≫ F.mapIso (ρ_ (𝟙_ C)))
  refine ⟨v.symm, ?_, fun u hu => ?_⟩
  · simpa only [IsUnitComparison, Iso.trans_hom, Iso.symm_inv, Functor.mapIso_hom,
      Category.assoc] using hv
  · have eq := uniq u.symm (by
      simpa only [IsUnitComparison, Iso.symm_hom, Iso.trans_hom, Functor.mapIso_hom,
        Category.assoc] using hu)
    exact congrArg Iso.symm eq

/-- Canonical unit, independent of the supplied witness that F preserves the
isomorphism class of the tensor unit. -/
def tensorUnitIso (a : Tensorator F) (w : 𝟙_ C ≅ F.obj (𝟙_ C)) : 𝟙_ C ≅ F.obj (𝟙_ C) :=
  (existsUnique_unit a w).exists.choose

theorem tensorUnitIso_spec (a : Tensorator F) (w : 𝟙_ C ≅ F.obj (𝟙_ C)) :
    IsUnitComparison a (tensorUnitIso a w) :=
  (existsUnique_unit a w).exists.choose_spec

theorem tensorUnitIso_eq (a : Tensorator F) (w u : 𝟙_ C ≅ F.obj (𝟙_ C))
    (hu : IsUnitComparison a u) : tensorUnitIso a w = u :=
  (existsUnique_unit a w).unique (tensorUnitIso_spec a w) hu

/-- An invertible transformation respecting the tensor comparison at (𝟙,𝟙)
preserves the canonical unit. No assumptions about its other components
at tensor products enter this argument. -/
theorem tensorUnitIso_natural {a : Tensorator F} {b : Tensorator G} (i : F ≅ G)
    (h : (a (𝟙_ C) (𝟙_ C)).hom ≫ i.hom.app (𝟙_ C ⊗ 𝟙_ C) =
      (i.hom.app (𝟙_ C) ⊗ₘ i.hom.app (𝟙_ C)) ≫ (b (𝟙_ C) (𝟙_ C)).hom)
    (w : 𝟙_ C ≅ F.obj (𝟙_ C)) (w' : 𝟙_ C ≅ G.obj (𝟙_ C)) :
    (tensorUnitIso a w).hom ≫ i.hom.app (𝟙_ C) = (tensorUnitIso b w').hom := by
  let I := 𝟙_ C
  let u := tensorUnitIso a w
  have eq : (a I I).hom ≫ F.map (ρ_ I).hom ≫ u.inv =
      (u.inv ⊗ₘ u.inv) ≫ (ρ_ I).hom := tensorUnitIso_spec a w
  have back : (b I I).hom ≫ i.inv.app (I ⊗ I) =
      (i.inv.app I ⊗ₘ i.inv.app I) ≫ (a I I).hom := by
    apply (cancel_mono (i.hom.app (I ⊗ I))).mp
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc, h,
      ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_app, id_tensorHom_id,
      Category.id_comp]
  have normalized : IsUnitComparison b (u ≪≫ i.app I) := by
    change (b I I).hom ≫ G.map (ρ_ I).hom ≫ i.inv.app I ≫ u.inv =
      ((i.inv.app I ≫ u.inv) ⊗ₘ (i.inv.app I ≫ u.inv)) ≫ (ρ_ I).hom
    rw [i.inv.naturality_assoc, ← Category.assoc (b I I).hom, back, Category.assoc,
      eq, ← Category.assoc, tensorHom_comp_tensorHom]
  exact congrArg Iso.hom (tensorUnitIso_eq b w' _ normalized).symm

/-- If the given tensorator underlies a strong monoidal structure, its
canonical unit agrees with the unit map of that structure. -/
theorem tensorUnitIso_eq_monoidal [F.Monoidal] (a : Tensorator F)
    (ha : ∀ X Y, (a X Y).hom = μ F X Y) (w : 𝟙_ C ≅ F.obj (𝟙_ C)) :
    tensorUnitIso a w = Functor.Monoidal.εIso F := by
  apply tensorUnitIso_eq
  let I := 𝟙_ C
  let u := Functor.Monoidal.εIso F
  change (a I I).hom ≫ F.map (ρ_ I).hom ≫ u.inv = (u.inv ⊗ₘ u.inv) ≫ (ρ_ I).hom
  rw [ha, tensorHom_def', Category.assoc, rightUnitor_naturality, right_unitality F]
  change _ = F.obj I ◁ u.inv ≫ (F.obj I ◁ u.hom ≫ _) ≫ u.inv
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp]
  rfl

/-- Specify the canonical strong monoidal structure attached to an
associative, natural tensorator when the functor preserves the unit up to
isomorphism. Its binary comparison is the prescribed one. -/
@[instance_reducible] def Coherent.monoidal {a : Tensorator F} (h : Coherent a)
    (w : 𝟙_ C ≅ F.obj (𝟙_ C)) : F.Monoidal :=
  (coreMonoidalOfAssociativity F w a h.natural h.assoc).toMonoidal

theorem Coherent.monoidal_μ {a : Tensorator F} (h : Coherent a) (w : 𝟙_ C ≅ F.obj (𝟙_ C))
    (X Y : C) : letI := h.monoidal w; μ F X Y = (a X Y).hom := rfl

theorem Coherent.monoidal_ε {a : Tensorator F} (h : Coherent a) (w : 𝟙_ C ≅ F.obj (𝟙_ C)) :
    letI := h.monoidal w; ε F = (tensorUnitIso a w).hom := by
  let := h.monoidal w
  exact congrArg Iso.hom (tensorUnitIso_eq_monoidal a (fun _ _ => rfl) w).symm

end CatLib.Radford
