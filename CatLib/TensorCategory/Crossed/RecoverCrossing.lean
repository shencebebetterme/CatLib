/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:55:39 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Regular

/-! # Recovering a crossed braiding from its gauging

On the two identity summands of induced objects, the gauged braiding lands
in the summand indexed by the degree of the first input. Its matrix entry
there is the original crossed braiding. This tests uniqueness without a
faithfulness assumption on the grading or any restriction on characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction EquivariantObject
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} (B : CrossedBraiding γ)

/-- The only output summands are the degree-`g` translate of `Y` and the
identity summand of `X`. -/
theorem induction_column {X : C} {g : G} (hx : γ.component k C g X) (Y : C) :
    (inductionι G X ⊗ₘ inductionι G Y) ≫
        (B.gaugedIso ((induction G C).obj X) ((induction G C).obj Y)).hom.hom =
      (B.cross hx Y).hom ≫ (biproduct.ι (orbit G Y) g ⊗ₘ inductionι G X) := by
  let T := (induction G C).obj Y
  change (_ ⊗ₘ _) ≫ (B.exchange ((induction G C).obj X).obj T).hom = _
  rw [tensorHom_def', Category.assoc, B.exchange_left, ← Category.assoc,
    B.exchange_homogeneous hx, B.withIso_hom, B.naturality_right_assoc]
  simp only [Category.assoc]
  erw [← comp_whiskerRight_assoc, map_inductionι, tensorHom_def]
  rfl

/-- The matrix entry in the specified degree of an arbitrary equivariant
braiding, evaluated on the identity summands of the two induced objects. -/
def crossingEntry (b : BraidedCategory (EquivariantObject G C)) (g : G) (X Y : C) :
    X ⊗ Y ⟶ (act C g).obj Y ⊗ X :=
  (inductionι G X ⊗ₘ inductionι G Y) ≫
    (b.braiding ((induction G C).obj X) ((induction G C).obj Y)).hom.hom ≫
    (biproduct.π (orbit G Y) g ⊗ₘ inductionπ G X)

/-- Extracting the entry of the gauged braiding in degree `g` recovers the
original crossing at every homogeneous input of degree `g`. -/
theorem crossingEntry_gauging {X : C} {g : G} (hx : γ.component k C g X) (Y : C) :
    crossingEntry B.gauging g X Y = (B.cross hx Y).hom := by
  unfold crossingEntry
  rw [← Category.assoc, show B.gauging.braiding _ _ = B.gaugedIso _ _ from rfl,
    B.induction_column hx, Category.assoc, tensorHom_comp_tensorHom, inductionι_π,
    biproduct.ι_π_self, tensorHom_id, id_whiskerRight, Category.comp_id]

/-- Outside the homogeneous degree this matrix entry vanishes. -/
theorem crossingEntry_gauging_ne {X : C} {g h : G} (hx : γ.component k C g X)
    (ne : g ≠ h) (Y : C) : crossingEntry B.gauging h X Y = 0 := by
  unfold crossingEntry
  rw [← Category.assoc, show B.gauging.braiding _ _ = B.gaugedIso _ _ from rfl,
    B.induction_column hx, Category.assoc, tensorHom_comp_tensorHom, inductionι_π,
    biproduct.ι_π_ne _ ne, tensorHom_id, MonoidalPreadditive.zero_whiskerRight, comp_zero]

/-- The monodromy blocks of the induced tensor unit distinguish all simple
degrees, even for gradings with empty components. -/
theorem degree_eq_of_gauging_eq {δ : FusionGrading k C G} (A : CrossedBraiding δ)
    (e : B.gauging = A.gauging) (i : SimpleClass C) : γ.degree i = δ.degree i := by
  let hx := (γ.component_simple_rep _ i).mpr rfl
  let hy := (δ.component_simple_rep _ i).mpr rfl
  by_contra ne
  let c := B.cross hx (𝟙_ C)
  have zero : c.hom = 0 := by
    rw [← B.crossingEntry_gauging hx, e]
    exact A.crossingEntry_gauging_ne hy (Ne.symm ne) _
  have z : IsZero (i.rep ⊗ 𝟙_ C) := (IsZero.iff_id_eq_zero _).mpr
    (by rw [← c.hom_inv_id, zero, zero_comp])
  exact Simple.not_isZero i.rep (z.of_iso (ρ_ i.rep).symm)

/-- On a fixed tensor action the gauged braiding determines both the grading and
the crossed structure. The statement includes all gradings of the given group. -/
theorem gauging_injective :
    Function.Injective (fun t : Σ δ : FusionGrading k C G, CrossedBraiding δ => t.2.gauging) := by
  rintro ⟨γ,B⟩ ⟨δ,A⟩ e
  change B.gauging = A.gauging at e
  have degrees := funext (B.degree_eq_of_gauging_eq A e)
  have eq : γ = δ := by cases γ; cases δ; congr 1
  subst δ
  have crosses : @B.cross = @A.cross := by
    funext g X hx Y
    apply Iso.ext
    rw [← B.crossingEntry_gauging hx, e, A.crossingEntry_gauging hx]
  have h : B = A := by cases B; cases A; congr
  subst A
  rfl

end CatLib.CrossedBraiding
