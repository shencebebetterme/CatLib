/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:13:25 +08:00
-/
module

public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.FusionCategory.MugerDecomposition
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Müger decomposition for two tensor embeddings

If `F : C ⥤ E` and `G : D ⥤ E` are fully faithful braided tensor functors,
`C` is nondegenerate and `im G = (im F)′`, the exterior product
`(X,Y) ↦ F(X) ⊗ G(Y)` induces a braided Deligne equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A fully faithful functor onto the objects satisfying `P` identifies its source with
the full subcategory on `P`. Its restriction followed by inclusion is definitionally `F`. -/
def equivalenceToFullImage {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    (ff : F.FullyFaithful) (P : ObjectProperty D) (h : ∀ Z, P Z ↔ F.essImage Z) :
    C ≌ P.FullSubcategory := by
  letI := ff.full
  letI := ff.faithful
  let L := P.lift F (fun X => (h _).mpr (F.obj_mem_essImage X))
  letI : L.EssSurj := ⟨fun Z => by
    obtain ⟨X, ⟨e⟩⟩ := (h Z.obj).mp Z.property
    exact ⟨X, ⟨P.isoMk e⟩⟩⟩
  letI : L.IsEquivalence := {
    full := inferInstanceAs (P.lift F _).Full
    faithful := inferInstanceAs (P.lift F _).Faithful
    essSurj := inferInstance }
  exact L.asEquivalence

/-- A braided factorization of `H` through an exterior functor `B`: an equivalence
`e : P ≌ E`, an identification `B ⋙ e ≅ H`, and a braided structure on the given
exterior functor for the transported tensor on `P`. -/
structure BraidedTensorFactorization {K P E : Type*} [Category* K] [Category* P] [Category* E]
    [MonoidalCategory K] [BraidedCategory K] [MonoidalCategory E] [BraidedCategory E]
    (B : K ⥤ P) (H : K ⥤ E) where
  equivalence : P ≌ E
  comparison : B ⋙ equivalence.functor ≅ H
  exteriorBraided : (show K ⥤ Monoidal.Transported equivalence.symm from B).Braided

namespace BraidedTensorFactorization
variable {K P E : Type*} [Category* K] [Category* P] [Category* E]
  [MonoidalCategory K] [BraidedCategory K] [MonoidalCategory E] [BraidedCategory E]
  {B : K ⥤ P} {H : K ⥤ E} (d : BraidedTensorFactorization B H)

/-- The equivalence `P ≌ E` with its transported braided tensor structure on `P`. -/
abbrev braidedEquivalence : Monoidal.Transported d.equivalence.symm ≌ E :=
  (Monoidal.equivalenceTransported d.equivalence.symm).symm

instance : d.braidedEquivalence.functor.Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported d.equivalence.symm).inverse.Braided
instance : d.braidedEquivalence.inverse.Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported d.equivalence.symm).functor.Braided

end BraidedTensorFactorization

namespace FusionImage
section Braiding
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
  (F : C ⥤ E) [F.Braided] (G : D ⥤ E) [G.Braided]
attribute [local instance] productBraiding
open Functor.LaxMonoidal BraidedCategory

/-- On commuting images, tensor multiplication preserves the componentwise braiding. -/
@[instance_reducible] def pairBraided (comm : ∀ X Y, Centralizes (F.obj X) (G.obj Y)) :
    (F.prod G ⋙ tensor E).Braided where
  toMonoidal := inferInstance
  braided X Y := by
    have h := (centralizes_iff_braiding ..).mp (comm X.1 Y.2).symm
    have cross := tensorμ_braiding_of_centralizes (F.obj X.1) (G.obj X.2) (F.obj Y.1) (G.obj Y.2) h
    change (tensorμ _ _ _ _ ≫ (μ F X.1 Y.1 ⊗ₘ μ G X.2 Y.2)) ≫
        (F.map (β_ X.1 Y.1).hom ⊗ₘ G.map (β_ X.2 Y.2).hom) =
      (β_ _ _).hom ≫ tensorμ _ _ _ _ ≫ (μ F Y.1 X.1 ⊗ₘ μ G Y.2 X.2)
    rw [Category.assoc, tensorHom_comp_tensorHom, Functor.LaxBraided.braided,
      Functor.LaxBraided.braided, ← tensorHom_comp_tensorHom, reassoc_of% cross]

end Braiding

attribute [local instance] productBraiding
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C D E : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [Category.{u} E]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D] [BraidedFusionCategory k E]
  (F : C ⥤ E) [F.Additive] [F.Linear k] [F.Braided]
  (G : D ⥤ E) [G.Additive] [G.Linear k] [G.Braided]

/-- Tensor products of the two images give the bilinear functor `(X,Y) ↦ FX ⊗ GY`. -/
def pairBilinear : RightExactBilinearFunctor k C D E := by
  let (X : C) : Projective X := FusionCategory.projective k X
  let (Y : D) : Projective Y := FusionCategory.projective k Y
  let H := F.prod G ⋙ tensor E
  refine ⟨H, ?_, ?_⟩
  · intro Y
    let L := Prod.sectL C Y ⋙ H
    let : L.Additive := ⟨by
      intro X Z f g
      change F.map (f+g) ⊗ₘ G.map (𝟙 Y) = (F.map f ⊗ₘ G.map (𝟙 Y)) + (F.map g ⊗ₘ G.map (𝟙 Y))
      simp⟩
    let : L.Linear k := ⟨by
      intro X Z f a
      change F.map (a • f) ⊗ₘ G.map (𝟙 Y) = a • (F.map f ⊗ₘ G.map (𝟙 Y))
      simp⟩
    exact ⟨(exact_of_all_projective L).2, inferInstanceAs (L.Linear k)⟩
  · intro X
    let L := Prod.sectR X D ⋙ H
    let : L.Additive := ⟨by
      intro Y Z f g
      change F.map (𝟙 X) ⊗ₘ G.map (f+g) = (F.map (𝟙 X) ⊗ₘ G.map f) + (F.map (𝟙 X) ⊗ₘ G.map g)
      simp⟩
    let : L.Linear k := ⟨by
      intro Y Z f a
      change F.map (𝟙 X) ⊗ₘ G.map (a • f) = a • (F.map (𝟙 X) ⊗ₘ G.map f)
      simp⟩
    exact ⟨(exact_of_all_projective L).2, inferInstanceAs (L.Linear k)⟩

variable [CharZero k] (ff : F.FullyFaithful) (gg : G.FullyFaithful)
  (test : ∀ W, G.essImage W ↔ ∀ X, Centralizes (F.obj X) W)
  (nd : IsMugerNondegenerate C)

/-- A fully faithful braided tensor functor on nondegenerate `C` has nondegenerate image. -/
theorem nondegenerate_image (k : Type*) [Field k] [IsAlgClosed k] {C E : Type*}
    [Category* C] [Category* E] [BraidedFusionCategory k C] [BraidedFusionCategory k E]
    (F : C ⥤ E) [F.Additive] [F.Linear k] [F.Braided] (ff : F.FullyFaithful)
    (nd : IsMugerNondegenerate C) [Fintype (SimpleClass E)] : IsMugerNondegenerate (classes k F ff).Category := by
  let := ff.faithful
  let S := classes k F ff
  let L := equivalenceToFullImage F ff S.property (property k F ff)
  let : L.functor.Monoidal := monoidalLift S.property F _
  let : L.functor.Additive := ⟨by intros; exact S.property.hom_ext F.map_add⟩
  funext Z
  apply propext
  constructor
  · intro tr
    let X := L.inverse.obj Z
    let e : L.functor.obj X ≅ Z := L.counitIso.app Z
    have tx : braidedCentralizer (⊤ : ObjectProperty C) X := by
      intro Y _
      apply (centralizes_map_iff F X Y).mp
      have hz := tr (L.functor.obj Y) trivial
      have hx := (hz.symm.of_mono_right e.hom).symm
      exact (centralizes_map_iff S.property.ι _ _).mpr hx
    obtain ⟨n,⟨s⟩⟩ := (isSumOfTensorUnits_map_iff L.functor L.fullyFaithfulFunctor X).mpr
      ((congrFun nd X).mp tx)
    exact ⟨n,⟨e.symm ≪≫ s⟩⟩
  · rintro ⟨n,⟨e⟩⟩ Y _
    exact ((Centralizes.biproduct_right (fun _ : Fin n => 𝟙_ S.Category)
      (fun _ => (Centralizes.unit_left Y).symm)).of_mono_right e.hom).symm

/-- The simple labels of two complementary braided images, before any
choice of Deligne model. This is also the label system for Witt products. -/
def pairLabels :
    Σ e : SimpleClass C × SimpleClass D ≃ SimpleClass E,
      ∀ i j, (e (i,j)).rep ≅ F.obj i.rep ⊗ G.obj j.rep := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := E)
  letI := Fintype.ofFinite (SimpleClass E)
  let S := classes k F ff
  have h : S.centralizer = classes k G gg := centralizer_eq k F ff G gg test
  let e := equivalenceToFullImage F ff S.property (property k F ff)
  let f := equivalenceToFullImage G gg S.centralizer.property (by
    intro W
    rw [h]
    exact property k G gg W)
  let a := SimpleClass.equivOfEquivalence e
  let b := SimpleClass.equivOfEquivalence f
  have nd := nondegenerate_image k F ff nd
  refine ⟨(a.prodCongr b).trans (S.multiplicationEquiv nd), fun i j => ?_⟩
  let v := S.property.ι.mapIso (SimpleClass.mapRepIso e.functor i)
  let w := S.centralizer.property.ι.mapIso (SimpleClass.mapRepIso f.functor j)
  exact S.multiplicationRepIso nd (a i) (b j) ≪≫ asIso (v.hom ⊗ₘ w.hom)

variable {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
  (T : DeligneTensorProduct.{u,u+1} k C D P)

include ff gg nd test in
/-- Multiplying the two images extends to an equivalence `C ⊠ D ≌ E` for every Deligne model. -/
theorem isEquivalence_pairLift : (T.lift (pairBilinear k F G)).obj.IsEquivalence := by
  let c := DeligneTensorProduct.labelEquiv k C
  let d := DeligneTensorProduct.labelEquiv k D
  let p := pairLabels k F G ff gg test nd
  apply T.isEquivalence_lift_of_simplePairs _ c d
    (split_of_isAlgClosed _ k) (split_of_isAlgClosed _ k) (split_of_isAlgClosed E k)
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) ((c.prodCongr d).trans p.1)
  exact fun i j => (p.2 (c i) (d j)).symm

/-- The equivalence whose restriction to exterior products is `(X,Y) ↦ FX ⊗ GY`. -/
def decomposition : P ≌ E :=
  letI := isEquivalence_pairLift k F G ff gg test nd T
  (T.lift (pairBilinear k F G)).obj.asEquivalence

/-- The Deligne model with the tensor and braiding induced by multiplication in `E`. -/
abbrev DecompositionProduct := Monoidal.Transported (decomposition k F G ff gg test nd T).symm

/-- The multiplication equivalence `C ⊠ D ≌ E` in its braided tensor structure. -/
abbrev braidedDecomposition : DecompositionProduct k F G ff gg test nd T ≌ E :=
  (Monoidal.equivalenceTransported (decomposition k F G ff gg test nd T).symm).symm

instance : (braidedDecomposition k F G ff gg test nd T).functor.Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported (decomposition k F G ff gg test nd T).symm).inverse.Braided

instance : (braidedDecomposition k F G ff gg test nd T).inverse.Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported (decomposition k F G ff gg test nd T).symm).functor.Braided

/-- The exterior bifunctor on the two original categories, with their given braidings. -/
abbrev exterior : C × D ⥤ DecompositionProduct k F G ff gg test nd T := T.tensor.obj

/-- Under the braided equivalence, `X ⊠ Y ≅ F(X) ⊗ G(Y)` naturally in both variables. -/
def exteriorIso : exterior k F G ff gg test nd T ⋙ (braidedDecomposition k F G ff gg test nd T).functor ≅
    F.prod G ⋙ tensor E :=
  T.liftIso (pairBilinear k F G)

/-- The exterior product is braided for the original componentwise crossing on `C × D`. -/
@[instance_reducible] def exteriorBraided : (exterior k F G ff gg test nd T).Braided := by
  letI := pairBraided F G (fun X Y => (test _).mp (G.obj_mem_essImage Y) X)
  let e := braidedDecomposition k F G ff gg test nd T
  let i : (F.prod G ⋙ tensor E) ⋙ e.inverse ≅ exterior k F G ff gg test nd T :=
    Functor.isoWhiskerRight (exteriorIso k F G ff gg test nd T).symm _ ≪≫
      Functor.isoWhiskerLeft T.tensor.obj (decomposition k F G ff gg test nd T).unitIso.symm
  letI := Functor.Monoidal.transport i
  letI := Functor.Monoidal.natTransIsMonoidal_of_transport i
  let h := Functor.LaxBraided.ofNatIso i
  exact { braided := h.braided }

/-- The complementary embeddings give the braided factorization of
`F(-) ⊗ G(-)` through the exterior product of `T`. -/
def factorization : BraidedTensorFactorization T.tensor.obj (F.prod G ⋙ tensor E) where
  equivalence := decomposition k F G ff gg test nd T
  comparison := T.liftIso (pairBilinear k F G)
  exteriorBraided := exteriorBraided k F G ff gg test nd T

end FusionImage
end CatLib
