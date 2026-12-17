/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:27:15 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.UnitTransport
public import CatLib.TensorCategory.Crossed.Gauging

/-! # Crossed braidings from an arbitrary braided action

Put the entire category in degree `1`. The crossing is the ordinary
braiding followed by the identification `Y ≅ T 1 Y`. The zero object
belongs to every fiber, so the construction also treats the unique maps
between zero objects in the unsupported degrees. Gauging recovers the
ordinary equivariantization of a braided action.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory BraidedCategory CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] (G : Type*) [Group G]

/-- The grading concentrated in degree `1` sends every simple to the identity of `G`. -/
def FusionGrading.trivial : FusionGrading k C G where
  degree _ := 1
  mul_degree _ _ _ _ := (one_mul _).symm

variable {C G}

/-- In the grading concentrated in degree `1`, the unsupported components
contain exactly the zero objects. -/
theorem FusionGrading.trivial_component_iff (g : G) (X : C) :
    (trivial k C G).component k C g X ↔ g = 1 ∨ IsZero X := by
  constructor
  · intro h
    by_cases p : g = 1
    · exact Or.inl p
    right
    apply (IsZero.iff_id_eq_zero X).mpr
    apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := k) X)
    intro i f
    have z : f = 0 := by
      by_contra a
      exact p (h i ⟨f,a⟩).symm
    simp [z]
  · rintro (rfl|h) i ⟨f,nz⟩
    · rfl
    · exact (nz (h.eq_of_tgt _ _)).elim

variable {k} [BraidedCategory C] [CategoricalGroupAction G C]
namespace CrossedBraiding

variable {g : G} {X : C}

/-- For the trivial grading, insert the canonical action of `1` after the braiding. -/
def trivialGradingIso (hx : (FusionGrading.trivial k C G).component k C g X) (Y : C) :
    X ⊗ Y ≅ (act C g).obj Y ⊗ X :=
  if p : g = 1 then β_ X Y ≪≫ (insertOne p Y ⊗ᵢ Iso.refl X)
  else
    let z := ((FusionGrading.trivial_component_iff k _ _).mp hx).resolve_left p
    ((tensorRight Y).map_isZero z).iso ((tensorLeft ((act C g).obj Y)).map_isZero z)

@[reassoc] theorem trivialGradingIso_hom
    (hx : (FusionGrading.trivial k C G).component k C g X) (e : g = 1) (Y : C) :
    (trivialGradingIso hx Y).hom = (β_ X Y).hom ≫ (insertOne e Y).hom ▷ X := by
  simp [trivialGradingIso, dite_eq_left e]

@[reassoc] theorem trivialGradingIso_one
    (hx : (FusionGrading.trivial k C G).component k C 1 X) (Y : C) :
    (trivialGradingIso hx Y).hom = (β_ X Y).hom ≫ (oneIso G C).inv.app Y ▷ X :=
  trivialGradingIso_hom hx rfl Y

omit [BraidedCategory C] in
theorem trivialGrading_translate (h : G) (hx : (FusionGrading.trivial k C G).component k C g X) :
    (FusionGrading.trivial k C G).component k C (h * g * h⁻¹) ((act C h).obj X) := by
  rw [FusionGrading.trivial_component_iff] at hx ⊢
  rcases hx with rfl|z
  · exact Or.inl (by simp)
  · exact Or.inr ((act C h).map_isZero z)

/-- The crossed structure attached to any braided action on a trivially graded category. -/
def trivialGrading (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] [BraidedCategory C]
    (G : Type*) [Group G] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [IsBraidedGroupAction G C] : CrossedBraiding (FusionGrading.trivial k C G) where
  translate h {g X} hx := trivialGrading_translate h hx
  cross := trivialGradingIso
  naturality_left {g X X'} hx hx' f Y := by
    by_cases p : g = 1
    · subst g
      rw [trivialGradingIso_one, trivialGradingIso_one, braiding_naturality_left_assoc,
        whisker_exchange, Category.assoc]
    · exact ((tensorRight Y).map_isZero
        (((FusionGrading.trivial_component_iff k _ _).mp hx).resolve_left p)).eq_of_src _ _
  naturality_right {g X Y Y'} hx f := by
    by_cases p : g = 1
    · subst g
      rw [trivialGradingIso_one, trivialGradingIso_one, braiding_naturality_right_assoc,
        Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
      exact congrArg (fun q => (β_ X Y).hom ≫ q ▷ X) ((oneIso G C).inv.naturality f)
    · exact ((tensorRight Y).map_isZero
        (((FusionGrading.trivial_component_iff k _ _).mp hx).resolve_left p)).eq_of_src _ _
  equivariance h {g X} hx Y := by
    by_cases p : g = 1
    · subst g
      erw [trivialGradingIso_one, trivialGradingIso_hom _ (show h * 1 * h⁻¹ = 1 by simp),
        Functor.map_comp, Category.assoc, ← δ_natural_left_assoc,
        reassoc_of% IsBraidedGroupAction.braided h X Y, μ_δ_assoc, ← comp_whiskerRight, insertOne_conjugate]
    · have z := ((FusionGrading.trivial_component_iff k _ _).mp hx).resolve_left p
      exact ((tensorRight ((act C h).obj Y)).map_isZero ((act C h).map_isZero z)).eq_of_src _ _
  hexagon_forward {g X} hx Y Z := by
    by_cases p : g = 1
    · subst g
      have a := associator_naturality ((oneIso G C).inv.app Y) ((oneIso G C).inv.app Z) (𝟙 X)
      simp only [tensorHom_id] at a
      erw [trivialGradingIso_one, trivialGradingIso_one, trivialGradingIso_one,
        Category.assoc, ← comp_whiskerRight_assoc, oneIso_inv_tensor, a,
        BraidedCategory.hexagon_forward_assoc]
      simp only [tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      erw [whisker_exchange_assoc, associator_naturality_left_assoc]
      rfl
    · have z := ((FusionGrading.trivial_component_iff k _ _).mp hx).resolve_left p
      exact ((tensorRight Z).map_isZero ((tensorRight Y).map_isZero z)).eq_of_src _ _
  hexagon_reverse {g h X Y} hx hy Z := by
    by_cases p : g = 1
    · subst g
      by_cases q : h = 1
      · subst h
        erw [trivialGradingIso_hom _ (one_mul (1 : G)), trivialGradingIso_one,
          trivialGradingIso_one, Category.assoc, ← comp_whiskerRight_assoc, insertOne_mul,
          associator_inv_naturality_left, BraidedCategory.hexagon_reverse_assoc]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        erw [associator_inv_naturality_middle_assoc,
          ← comp_whiskerRight_assoc (X ◁ (oneIso G C).inv.app Z),
          braiding_naturality_right, comp_whiskerRight, Category.assoc]
        rfl
      · have z := ((FusionGrading.trivial_component_iff k _ _).mp hy).resolve_left q
        exact ((tensorLeft X).map_isZero ((tensorRight Z).map_isZero z)).eq_of_src _ _
    · have z := ((FusionGrading.trivial_component_iff k _ _).mp hx).resolve_left p
      exact ((tensorRight (Y ⊗ Z)).map_isZero z).eq_of_src _ _
  unit_right {g X} hx := by
    by_cases p : g = 1
    · subst g
      erw [trivialGradingIso_one, Category.assoc, ← comp_whiskerRight, oneIso_inv_unit,
        id_whiskerRight, Category.comp_id, braiding_tensorUnit_right]
    · have z := ((FusionGrading.trivial_component_iff k _ _).mp hx).resolve_left p
      exact ((tensorRight (𝟙_ C)).map_isZero z).eq_of_src _ _
  unit_left Y := by
    erw [trivialGradingIso_one, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id_app,
      id_whiskerRight, Category.comp_id, braiding_tensorUnit_left]

variable [TensorGroupAction k G C] [IsBraidedGroupAction G C]

/-- Gauging the grading concentrated in degree `1` yields the usual braiding
on equivariant objects for the given braided action. -/
theorem gauging_trivialGrading (X Y : EquivariantObject G C) :
    letI := (trivialGrading k C G).gauging
    (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom := by
  have hx : (FusionGrading.trivial k C G).component k C 1 X.obj := fun _ _ => rfl
  rw [gauging_hom, exchange_homogeneous _ hx, withIso_hom, EquivariantObject.u_one]
  change (trivialGradingIso hx Y.obj).hom ≫ (oneIso G C).hom.app Y.obj ▷ X.obj = _
  erw [trivialGradingIso_one, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id_app,
    id_whiskerRight, Category.comp_id]

/-- Equality of the actual equivariant isomorphisms follows by faithfulness
of the forgetful functor `Cᴳ ⥤ C`. -/
theorem gaugedIso_trivialGrading (X Y : EquivariantObject G C) :
    (trivialGrading k C G).gaugedIso X Y = EquivariantObject.braidingIso X Y := by
  apply Iso.ext
  apply EquivariantObject.Hom.ext
  exact gauging_trivialGrading (k := k) X Y

end CrossedBraiding
end CatLib
