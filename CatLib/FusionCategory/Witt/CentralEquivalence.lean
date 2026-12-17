/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:05:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor
public import CatLib.TensorCategory.BraidedAutoequivalence
public import Mathlib.CategoryTheory.Monoidal.Center
public import CatLib.FusionCategory.Center.Linear

/-! # Comparing two central presentations of one tensor category

Let `F : C ⥤ Z(B)` and `G : D ⥤ Z(B)` be braided functors with
centralizing images. A monoidal comparison `H : C ⥤ D` between their
underlying functors is braided into `Dʳᵉᵛ` if the underlying functor
of `G` is faithful. In particular two tensor equivalences to `B` with
such lifts yield a braided equivalence `C ≃ Dʳᵉᵛ`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory B]
  [BraidedCategory C] [BraidedCategory D]

/-- For a centralizing pair `P,Q`, the crossing of `P` with any image of
`Q` is obtained from the inverse crossing of `Q` past any input to `P`. -/
@[reassoc] theorem crossing_of_centralizes {P Q : Center B} (h : Centralizes P Q)
    {V W : B} (p : V ⟶ P.1) (q : Q.1 ⟶ W) :
    (p ⊗ₘ q) ≫ (P.2.β W).hom = (Q.2.β V).inv ≫ (q ⊗ₘ p) := by
  have c : (Q.2.β P.1).hom ≫ (P.2.β Q.1).hom = 𝟙 _ := congrArg Center.Hom.f h.symm
  apply (cancel_epi (Q.2.β V).hom).mp
  rw [Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_def, Category.assoc, P.2.naturality,
    ← Q.2.naturality_assoc, reassoc_of% c, MonoidalCategory.tensorHom_def']

variable (F : C ⥤ Center B) [F.Braided]
local notation "f" => (F ⋙ Center.forget B)

/-- The underlying tensorator carries the source braiding to the half-braiding. -/
@[reassoc] theorem centralFunctor_braiding (X Y : C) :
    μ (f) X Y ≫ (f).map (β_ X Y).hom =
      ((F.obj X).2.β (F.obj Y).1).hom ≫ μ (f) Y X := by
  change (𝟙 _ ≫ (μ F X Y).f) ≫ (F.map (β_ X Y).hom).f =
    _ ≫ 𝟙 _ ≫ (μ F Y X).f
  rw [Category.id_comp, Category.id_comp]
  exact congrArg Center.Hom.f (Functor.LaxBraided.braided (F := F) X Y)

/-- The corresponding equation for the inverse crossing. -/
@[reassoc] theorem centralFunctor_braiding_inv (X Y : C) :
    ((F.obj X).2.β (F.obj Y).1).inv ≫ μ (f) X Y =
      μ (f) Y X ≫ (f).map (β_ X Y).inv := by
  apply (cancel_mono ((f).map (β_ X Y).hom)).mp
  rw [Category.assoc, centralFunctor_braiding, Iso.inv_hom_id_assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

variable (G : D ⥤ Center B) [G.Braided]
local notation "g" => (G ⋙ Center.forget B)

/-- A monoidal identification `U G H ≅ U F` forces `H` to reverse the braiding
when the two central lifts commute and `U G` is faithful. -/
theorem comparison_reverses_braiding [(g).Faithful]
    (comm : ∀ X Y, Centralizes (F.obj X) (G.obj Y))
    (H : C ⥤ D) [H.Monoidal] (e : H ⋙ (g) ≅ (f)) [e.hom.IsMonoidal]
    (X Y : C) : μ H X Y ≫ H.map (β_ X Y).hom =
      (β_ (H.obj Y) (H.obj X)).inv ≫ μ H Y X := by
  apply (g).map_injective
  apply (cancel_epi (μ (g) (H.obj X) (H.obj Y))).mp
  apply (cancel_mono (e.hom.app (Y ⊗ X))).mp
  rw [Functor.map_comp, Functor.map_comp]
  have w : μ (H ⋙ (g)) X Y ≫ (H ⋙ (g)).map (β_ X Y).hom ≫ e.hom.app (Y ⊗ X) =
      ((G.obj (H.obj Y)).2.β (G.obj (H.obj X)).1).inv ≫
        μ (H ⋙ (g)) Y X ≫ e.hom.app (Y ⊗ X) := by
    rw [e.hom.naturality, NatTrans.IsMonoidal.tensor_assoc, centralFunctor_braiding,
      NatTrans.IsMonoidal.tensor]
    exact crossing_of_centralizes_assoc (comm X (H.obj Y)) (e.hom.app X) (e.hom.app Y) _
  rw [comp_μ H (g), comp_μ H (g)] at w
  simp only [Category.assoc] at w ⊢
  rw [centralFunctor_braiding_inv_assoc] at w
  exact w

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive B] [Linear k B] [MonoidalPreadditive B] [MonoidalLinear k B]
  [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]

/-- If `U F` and `U G` are tensor equivalences with centralizing braided lifts,
the comparison `(U G)⁻¹ ∘ U F` is a linear braided equivalence to `Dʳᵉᵛ`. -/
def equivalenceOfCentralizingLifts [(f).IsEquivalence] [(g).IsEquivalence]
    (comm : ∀ X Y, Centralizes (F.obj X) (G.obj Y)) :
    letI := reverseBraiding D
    LinearBraidedEquivalence k C D := by
  let E := (g).asEquivalence
  let mG : (g).Monoidal := inferInstance
  letI : E.functor.Monoidal := mG
  letI : E.functor.Additive := inferInstanceAs (g).Additive
  letI : E.functor.Linear k := inferInstanceAs ((g).Linear k)
  letI := E.inverseMonoidal
  letI : E.counitIso.hom.IsMonoidal := inferInstanceAs E.counit.IsMonoidal
  let H := (f) ⋙ E.inverse
  let e : H ⋙ E.functor ≅ (f) := Functor.associator (f) E.inverse E.functor ≪≫
    Functor.isoWhiskerLeft (f) E.counitIso ≪≫ (f).rightUnitor
  letI : e.hom.IsMonoidal := by unfold e; simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]; infer_instance
  have w := comparison_reverses_braiding F G comm H e
  let m : H.Monoidal := inferInstance
  letI := reverseBraiding D
  exact { equiv := (f).asEquivalence.trans E.symm
          braided := { m with braided := w }
          additive := inferInstanceAs H.Additive
          linear := inferInstanceAs (H.Linear k) }

end CatLib.FusionCenter
