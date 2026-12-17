/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:16:33 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging
public import CatLib.TensorCategory.Equivariantization.Adjunction
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic
public import CatLib.FusionCategory.Grading.TensorSupport

/-! # Detecting the neutral component after gauging

For an equivariant object `Y`, the monodromy on a degree-`g` summand of `X`
acts by `g` on `Hom(𝟙, Y.obj)`. The induced tensor unit contains the regular
permutation representation, which detects every nonidentity element.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
namespace CatLib.CrossedBraiding
open CategoricalGroupAction

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]
  {γ : FusionGrading k C G} (B : CrossedBraiding γ)

open CategoryTheory.Limits EquivariantObject Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Read the monodromy of equivariant objects as an equality of morphisms in `C`. -/
theorem centralizes_iff (X Y : EquivariantObject G C) :
    letI := B.gauging
    Centralizes X Y ↔
      (B.exchange X.obj Y).hom ≫ (B.exchange Y.obj X).hom = 𝟙 (X.obj ⊗ Y.obj) := by
  let := B.gauging
  exact ⟨fun h => congrArg EquivariantObject.Hom.hom h, fun h => EquivariantObject.Hom.ext h⟩

/-- Translation acts on a vector `f : 𝟙_ C ⟶ Y.obj` by applying the tensor
functor and the equivariant structure of `Y`. -/
def translateVector (Y : EquivariantObject G C) (g : G) (f : 𝟙_ C ⟶ Y.obj) : 𝟙_ C ⟶ Y.obj :=
  ε (act C g) ≫ (act C g).map f ≫ (Y.u g).hom

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
@[simp] theorem translateVector_one (Y : EquivariantObject G C) (f : 𝟙_ C ⟶ Y.obj) :
    translateVector Y 1 f = f := by
  rw [translateVector, Y.u_one, (oneIso G C).hom.naturality, ← Category.assoc, NatTrans.IsMonoidal.unit]
  exact Category.id_comp _

/-- The unit crossing on the left is independent of the equivariant structure. -/
theorem exchange_unit (Y : EquivariantObject G C) :
    (B.exchange (𝟙_ C) Y).hom = (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv := by
  rw [B.exchange_homogeneous (γ.component k C 1).prop_unit, withIso_hom, Y.u_one]
  exact B.unit_left _

theorem exchange_vector {X : C} {g : G} (hx : γ.component k C g X)
    (Y : EquivariantObject G C) (f : 𝟙_ C ⟶ Y.obj) :
    X ◁ f ≫ (B.exchange X Y).hom =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ translateVector Y g f ▷ X := by
  rw [B.exchange_homogeneous hx, withIso_hom, B.naturality_right_assoc, translateVector,
    ← Category.assoc (ρ_ X).hom, ← B.unit_right hx, Category.assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, η_ε_assoc]

/-- Double braiding on a homogeneous inclusion `j : U ⟶ X.obj` and a unit
vector `f` leaves `j` unchanged and translates `f` by the degree of `U`. -/
theorem monodromy_vector (X Y : EquivariantObject G C) {U : C} {g : G}
    (hu : γ.component k C g U) (j : U ⟶ X.obj) (f : 𝟙_ C ⟶ Y.obj) :
    (j ⊗ₘ f) ≫ (B.exchange X.obj Y).hom ≫ (B.exchange Y.obj X).hom =
      j ⊗ₘ translateVector Y g f := by
  rw [tensorHom_def', Category.assoc, B.exchange_left_assoc, ← Category.assoc,
    B.exchange_vector hu, Category.assoc, Category.assoc, ← whisker_exchange_assoc,
    B.exchange_left, B.exchange_unit]
  simp only [Category.assoc]
  rw [leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, rightUnitor_inv_naturality_assoc,
    Iso.hom_inv_id_assoc, tensorHom_def]

/-- Objects supported in the neutral component centralize all objects forgetting
to finite direct sums of `𝟙_ C`. -/
theorem centralizes_of_neutral_of_units (X Y : EquivariantObject G C)
    (hx : γ.component k C 1 X.obj) (hy : IsSumOfTensorUnits Y.obj) :
    letI := B.gauging
    Centralizes X Y := by
  apply (B.centralizes_iff X Y).mpr
  obtain ⟨n, ⟨e⟩⟩ := hy
  let V (_ : Fin n) := 𝟙_ C
  let F := tensorLeft X.obj
  apply (cancel_epi ((F.mapIso e ≪≫ F.mapBiproduct V).inv)).mp
  apply biproduct.hom_ext'
  intro i
  have hi : biproduct.ι (F.obj ∘ V) i ≫ (F.mapIso e ≪≫ F.mapBiproduct V).inv =
      F.map (biproduct.ι V i ≫ e.inv) := by
    change _ ≫ F.biproductComparison' V ≫ F.map _ = _
    rw [F.ι_biproductComparison'_assoc, F.map_comp]
  simp only [← Category.assoc, hi]
  erw [Category.assoc, Category.comp_id]
  have q := B.monodromy_vector X Y hx (𝟙 _) (biproduct.ι V i ≫ e.inv)
  rw [id_tensorHom, id_tensorHom, translateVector_one] at q
  exact q

variable [Finite G]

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
set_option backward.isDefEq.respectTransparency false in
/-- Translating the identity summand of `Ind (𝟙_ C)` lands in summand `g`. -/
theorem translate_inductionι (g : G) :
    translateVector ((induction G C).obj (𝟙_ C)) g (inductionι G _) =
      ε (act C g) ≫ biproduct.ι (orbit G (𝟙_ C)) g := by
  change ε (act C g) ≫ (act C g).map (inductionι G (𝟙_ C)) ≫ (inductionAction _ g).hom = _
  rw [map_inductionι]

set_option backward.isDefEq.respectTransparency false in
/-- Centralizing the regular object forces every simple summand of `X.obj`
to have degree `1`. -/
theorem neutral_of_centralizes_regular (X : EquivariantObject G C)
    (h : letI := B.gauging
         Centralizes X ((induction G C).obj (𝟙_ C))) :
    γ.component k C 1 X.obj := by
  rintro i ⟨j,hj⟩
  let R := (induction G C).obj (𝟙_ C)
  let v := inductionι G (𝟙_ C)
  have m := B.monodromy_vector X R ((γ.component_simple_rep _ i).mpr rfl) j v
  rw [(B.centralizes_iff X R).mp h, Category.comp_id] at m
  by_contra hn
  have zero : translateVector R (γ.degree i) v ≫ inductionπ G (𝟙_ C) = 0 := by
    rw [translate_inductionι, inductionπ, Category.assoc, biproduct.ι_π_assoc,
      dite_eq_right hn, zero_comp, comp_zero]
  have eq := congrArg (· ≫ (𝟙 X.obj ⊗ₘ inductionπ G (𝟙_ C))) m
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, zero, Category.comp_id,
    inductionι_π, tensorHom_id, tensorHom_def, MonoidalPreadditive.whiskerLeft_zero, comp_zero] at eq
  apply hj
  apply (cancel_epi (ρ_ i.rep).hom).mp
  rw [← rightUnitor_naturality, eq, zero_comp, comp_zero]

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- The induced unit is a sum of copies of `𝟙_ C` before gauging. -/
theorem regular_units :
    IsSumOfTensorUnits ((induction G C).obj (𝟙_ C)).obj := by
  apply (simpleSupport_unit_iff k _).mp
  rintro i ⟨f,hf⟩
  by_contra miss
  apply hf
  change _ = (0 : i.rep ⟶ ⨁ orbit G (𝟙_ C))
  apply biproduct.hom_ext
  intro g
  rw [zero_comp]
  by_contra hn
  apply miss
  have h : (simpleSupport {fusionUnitClass k}) ((act C g).obj (𝟙_ C)) :=
    (simpleSupport {fusionUnitClass k}).prop_of_mono ((fusionUnitClassRepIso k) ≪≫ εIso (act C g)).inv
      ((simpleSupport.rep_iff _ _).mpr rfl)
  exact h i ⟨_,hn⟩

end CatLib.CrossedBraiding
