module

public import CatLib.TQFT.Presented
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Determination of monoidal comparisons by upward colors

For an exact pairing `X ⊣ Y`, a monoidal transformation `α : F ⟶ G` carries
the transported cup and cap for `F` to those for `G`. Thus `α.app Y` inverts
the right mate of `α.app X`. The target needs no global choice of duals.

For a presented diagram category the upward colors generate all boundaries
under right duals, tensor products and the unit. This proves uniqueness of
comparisons for arbitrary additional diagram relations.
See EGNO, *Tensor Categories*, §2.10.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace MonoidalComparison
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- If `a ⊗ b` transports the cup and `b ⊗ a` transports the cap,
then `b` is a two-sided inverse of `aᘁ`. -/
theorem inverse_of_preserves_pairing {X U : D} [HasRightDual X] [HasRightDual U]
    (a : X ⟶ U) (b : Xᘁ ⟶ Uᘁ)
    (cup : η_ X (Xᘁ) ≫ (a ⊗ₘ b) = η_ U (Uᘁ))
    (cap : (b ⊗ₘ a) ≫ ε_ U (Uᘁ) = ε_ X (Xᘁ)) :
    b ≫ aᘁ = 𝟙 _ ∧ aᘁ ≫ b = 𝟙 _ := by
  constructor
  · have e : (b ≫ aᘁ) ▷ X ≫ ε_ X (Xᘁ) = 𝟙 (Xᘁ) ▷ X ≫ ε_ X (Xᘁ) := by
      rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
        id_whiskerRight, Category.id_comp]
      simpa only [MonoidalCategory.tensorHom_def, Category.assoc] using cap
    apply (cancel_mono (λ_ (Xᘁ)).inv).mp
    simpa only [tensorRightHomEquiv_whiskerRight_comp_evaluation] using
      congrArg (tensorRightHomEquiv (Xᘁ) X (Xᘁ) (𝟙_ D)) e
  · have e : η_ U (Uᘁ) ≫ U ◁ (aᘁ ≫ b) = η_ U (Uᘁ) ≫ U ◁ 𝟙 (Uᘁ) := by
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, coevaluation_comp_rightAdjointMate,
        whiskerLeft_id, Category.comp_id]
      simpa only [MonoidalCategory.tensorHom_def, Category.assoc] using cup
    apply (cancel_epi (ρ_ (Uᘁ)).hom).mp
    simpa only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] using
      congrArg (tensorLeftHomEquiv (𝟙_ D) U (Uᘁ) (Uᘁ)).symm e

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) [hα : α.IsMonoidal]
    (X Y : C) [ExactPairing X Y]

/-- Naturality at the cup gives `cup F ≫ (α.app X ⊗ α.app Y) = cup G`. -/
theorem cup :
    (mapExactPairing F X Y).coevaluation' ≫ (α.app X ⊗ₘ α.app Y) =
      (mapExactPairing G X Y).coevaluation' := by
  change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ _ = ε G ≫ G.map (η_ X Y) ≫ δ G X Y
  apply (cancel_mono (μ G X Y)).mp
  rw [Category.assoc, ← hα.tensor]
  simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.δ_μ,
    Category.comp_id, α.naturality, hα.unit_assoc]

/-- Naturality at the cap gives `(α.app Y ⊗ α.app X) ≫ cap G = cap F`. -/
theorem cap :
    (α.app Y ⊗ₘ α.app X) ≫ (mapExactPairing G X Y).evaluation' =
      (mapExactPairing F X Y).evaluation' := by
  have unit : α.app (𝟙_ C) ≫ η G = η F := by
    apply (cancel_epi (ε F)).mp
    rw [← Category.assoc, hα.unit, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  change _ ≫ μ G Y X ≫ G.map (ε_ X Y) ≫ η G = μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  rw [← Category.assoc, ← hα.tensor, Category.assoc, ← α.naturality_assoc, unit]

/-- In an exact pairing `X ⊣ Y`, the component at `X` determines the
component at `Y`, even for transformations not assumed invertible. -/
theorem app_eq_of_pairing (β : F ⟶ G) [β.IsMonoidal] (h : α.app X = β.app X) :
    α.app Y = β.app Y := by
  let : HasRightDual (F.obj X) :=
    { rightDual := F.obj Y, exact := mapExactPairing F X Y }
  let : HasRightDual (G.obj X) :=
    { rightDual := G.obj Y, exact := mapExactPairing G X Y }
  have ha := (inverse_of_preserves_pairing (α.app X) (α.app Y) (cup α X Y) (cap α X Y)).1
  have hb := (inverse_of_preserves_pairing (β.app X) (β.app Y) (cup β X Y) (cap β X Y)).2
  rw [h] at ha
  exact calc
    α.app Y = α.app Y ≫ (β.app X)ᘁ ≫ β.app Y := by erw [hb, Category.comp_id]
    _ = β.app Y := by erw [← Category.assoc, ha, Category.id_comp]

/-- Every monoidal transformation `F ⟶ G` out of a left rigid category is
invertible. At `Y` its inverse is the mate of the component at `ᘁY`. -/
theorem isIso_of_leftRigid [LeftRigidCategory C] : IsIso α := by
  refine (NatTrans.isIso_iff_isIso_app α).mpr ?_
  intro Y
  let X := (ᘁY : C)
  let : HasRightDual (F.obj X) :=
    { rightDual := F.obj Y, exact := mapExactPairing F X Y }
  let : HasRightDual (G.obj X) :=
    { rightDual := G.obj Y, exact := mapExactPairing G X Y }
  exact ⟨(α.app X)ᘁ, inverse_of_preserves_pairing (α.app X) (α.app Y)
    (cup α X Y) (cap α X Y)⟩

end MonoidalComparison

namespace TQFT.Presented
variable {ι : Type*} {Q : Word ι → Word ι → Type*} {R : Planar.Rules Q}
    {C : Type*} [Category* C] [MonoidalCategory C]
    {F G : Presented R ⥤ C} [F.Monoidal] [G.Monoidal]

/-- A monoidal transformation between interpretations of the presentation
is determined by its components at `up a` for `a : ι`. -/
theorem monoidalNatTrans_ext (α β : F ⟶ G) [hα : α.IsMonoidal] [hβ : β.IsMonoidal]
    (h : ∀ a : ι, α.app ⟨.of (.up a)⟩ = β.app ⟨.of (.up a)⟩) : α = β := by
  apply NatTrans.ext
  funext X
  obtain ⟨X⟩ := X
  induction X with
  | unit =>
    change α.app (𝟙_ (Presented R)) = β.app (𝟙_ (Presented R))
    apply (cancel_epi (ε F)).mp
    rw [hα.unit, hβ.unit]
  | of x =>
    cases x with
    | up a => exact h a
    | down a =>
      let X : Presented R := ⟨.of (.up a)⟩
      let := bends R X
      exact MonoidalComparison.app_eq_of_pairing α X ⟨X.word.reverse⟩ β (h a)
  | tensor X Y hx hy =>
    change α.app ((⟨X⟩ : Presented R) ⊗ ⟨Y⟩) = β.app ((⟨X⟩ : Presented R) ⊗ ⟨Y⟩)
    apply (cancel_epi (μ F ⟨X⟩ ⟨Y⟩)).mp
    rw [hα.tensor, hβ.tensor, hx, hy]

/-- It suffices to compare monoidal natural isomorphisms on `up a`. -/
theorem monoidalIso_ext (i j : F ≅ G) [i.hom.IsMonoidal] [j.hom.IsMonoidal]
    (h : ∀ a : ι, i.hom.app ⟨.of (.up a)⟩ = j.hom.app ⟨.of (.up a)⟩) : i = j :=
  Iso.ext (monoidalNatTrans_ext i.hom j.hom h)

end TQFT.Presented
end CatLib
