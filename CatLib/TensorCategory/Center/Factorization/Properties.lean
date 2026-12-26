/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.DrinfeldCenter.Factorization.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Centralizer.Properties
public import CatLib.CategoryTheory.Abelian.DeligneProduct.ProductFunctor.Properties
public import CatLib.TensorCategory.Center.Factorization
public import CatLib.TensorCategory.Center.PivotalCategory.Properties
public import CatLib.TensorCategory.CenterOfBraided.Properties
public import CatLib.TensorCategory.Equivalence.Modular
public import CatLib.TensorCategory.SubcategoryModular.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # The Drinfeld centre of a modular category as a product -/

open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory CategoryTheory.Limits

universe w v v₁ v₂ u u₁ u₂

/-! ### The essential image of a monoidal functor -/

section EssImage

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The essential image of a monoidal functor between right rigid categories is closed under
right duals. -/
theorem essImage_rightDual [RightRigidCategory C] [RightRigidCategory D] {W : D}
    (hW : F.essImage W) : F.essImage (Wᘁ : D) := by
  obtain ⟨X, ⟨e⟩⟩ := hW
  let p : ExactPairing (F.obj X) (F.obj (Xᘁ : C)) := CatLib.mapExactPairing F X (Xᘁ : C)
  let q : ExactPairing (F.obj X) (Wᘁ : D) := exactPairingCongrLeft e
  exact ⟨(Xᘁ : C), ⟨rightDualIso p q⟩⟩

end EssImage

namespace Center
open CategoryTheory.Center

/-! ### The two embeddings and their images -/

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The images of `Center.ofBraided C` and of `CatLib.FusionCenter.reverseBraided (A := C)` centralize each other. -/
theorem centralize_ofBraided_ofReverseBraided (X Y : C) :
    Centralizes ((Center.ofBraided C).obj X) ((CatLib.FusionCenter.reverseBraided (A := C)).obj Y) :=
  ((centralize_obj_ofBraided_iff ((CatLib.FusionCenter.reverseBraided (A := C)).obj Y) X).mpr rfl).symm

/-- The objects of the Drinfeld centre that centralize the essential image of `Center.ofBraided C` are
those of the essential image of `CatLib.FusionCenter.reverseBraided (A := C)` (Müger, Proposition 7.3). -/
theorem centralizer_essImage_ofBraided :
    braidedCentralizer (Center.ofBraided C).essImage = (CatLib.FusionCenter.reverseBraided (A := C)).essImage := by
  funext Y
  apply propext
  rw [centralizer_essImage_ofBraided_iff]
  constructor
  · intro h
    have comm : ∀ U : C, 𝟙 Y.1 ▷ U ≫ (Y.2.β U).hom =
        (((CatLib.FusionCenter.reverseBraided (A := C)).obj Y.1).2.β U).hom ≫
          U ◁ 𝟙 Y.1 := fun U => by
      change 𝟙 Y.1 ▷ U ≫ (Y.2.β U).hom =
        (β_ U Y.1).inv ≫ U ◁ 𝟙 Y.1
      rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id, h U]
      rfl
    let f : (CatLib.FusionCenter.reverseBraided (A := C)).obj Y.1 ⟶ Y := Center.Hom.mk (𝟙 _) comm
    have hf : IsIso ((Center.forget C).map f) := by
      change IsIso (𝟙 Y.1)
      infer_instance
    have : IsIso f := isIso_of_reflects_iso f (Center.forget C)
    exact ⟨Y.1, ⟨asIso f⟩⟩
  · rintro ⟨V, ⟨e⟩⟩ U
    have h1 := Center.Hom.comm e.hom U
    have h2 : IsIso ((Center.forget C).map e.hom) := inferInstance
    change (Center.forget C).map e.hom ▷ U ≫ (Y.2.β U).hom =
      (β_ U V).inv ≫ U ◁ (Center.forget C).map e.hom at h1
    rw [← cancel_epi ((Center.forget C).map e.hom ▷ U), h1]
    exact (BraidedCategory.braiding_inv_naturality_left _ _).symm

/-- The functor `Center.ofBraided C` is braided: its tensorator intertwines the image of the braiding
of `C` with the braiding of the centre. -/
theorem μ_comp_map_braiding_ofBraided (X Y : C) :
    Functor.LaxMonoidal.μ (Center.ofBraided C) X Y ≫ (Center.ofBraided C).map (β_ X Y).hom =
      (β_ ((Center.ofBraided C).obj X) ((Center.ofBraided C).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (Center.ofBraided C) Y X := by
  apply (Center.forget _).map_injective
  change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The functor `CatLib.FusionCenter.reverseBraided (A := C)` is braided for the reversed braiding of `C`: its tensorator
intertwines the image of the inverse braiding `c_{Y,X}⁻¹` of `C` with the braiding of the
centre. -/
theorem μ_comp_map_braiding_ofReverseBraided (X Y : C) :
    Functor.LaxMonoidal.μ (CatLib.FusionCenter.reverseBraided (A := C)) X Y ≫ (CatLib.FusionCenter.reverseBraided (A := C)).map (β_ Y X).inv =
      (β_ ((CatLib.FusionCenter.reverseBraided (A := C)).obj X) ((CatLib.FusionCenter.reverseBraided (A := C)).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (CatLib.FusionCenter.reverseBraided (A := C)) Y X := by
  apply (Center.forget _).map_injective
  change 𝟙 _ ≫ (β_ Y X).inv = (β_ Y X).inv ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The functor `(X, Y) ↦ (X, c_{X,–}) ⊗ (Y, c_{–,Y}⁻¹)` from `C × C` to the Drinfeld centre of a
braided category `C` is braided, when the first factor carries the braiding of `C` and the
second factor the reversed braiding. -/
theorem isProdBraided_ofBraided_ofReverseBraided :
    @IsProdBraided C _ _ _ C _ _ (reverseBraiding C) (Center C) _ _ _
      ((Center.ofBraided C).prod (CatLib.FusionCenter.reverseBraided (A := C)) ⋙ tensor (Center C)) _ :=
  @isProdBraided_prod_comp_tensor (Center C) _ _ _ C _ _ _ C _ _ (reverseBraiding C)
    (Center.ofBraided C) (CatLib.FusionCenter.reverseBraided (A := C))
    CatLib.centerOfBraided_preservesBraiding
    (@CatLib.centerOfBraided_preservesBraiding C _ _ (reverseBraiding C))
    centralize_ofBraided_ofReverseBraided

end Braided

section Functors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The functor `CatLib.FusionCenter.reverseBraided (A := C)` is faithful. -/
theorem faithful_ofReverseBraided : (CatLib.FusionCenter.reverseBraided (A := C)).Faithful :=
  @CatLib.TensorCategory.faithful_ofBraided C _ _ (reverseBraiding C)

/-- The functor `CatLib.FusionCenter.reverseBraided (A := C)` is full. -/
theorem full_ofReverseBraided : (CatLib.FusionCenter.reverseBraided (A := C)).Full :=
  @CatLib.TensorCategory.full_ofBraided C _ _ (reverseBraiding C)

variable [Preadditive C] [MonoidalPreadditive C]

/-- The functor `CatLib.FusionCenter.reverseBraided (A := C)` is additive. -/
theorem additive_ofReverseBraided : (CatLib.FusionCenter.reverseBraided (A := C)).Additive where
  map_add {_ _ f g} :=
    (Center.forget _).map_injective (forget_map_add ((CatLib.FusionCenter.reverseBraided (A := C)).map f) ((CatLib.FusionCenter.reverseBraided (A := C)).map g)).symm

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The functor `CatLib.FusionCenter.reverseBraided (A := C)` is linear. -/
theorem linear_ofReverseBraided :
    have := additive_ofReverseBraided (C := C)
    (CatLib.FusionCenter.reverseBraided (A := C)).Linear k :=
  have := additive_ofReverseBraided (C := C)
  { map_smul := fun f r =>
      (Center.forget _).map_injective (forget_map_smul k r ((CatLib.FusionCenter.reverseBraided (A := C)).map f)).symm }

end Functors

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- The forgetful functor sends the Drinfeld morphism of `(X, c_{X,–})`, an object of the
Drinfeld centre, to the Drinfeld morphism of `X`. -/
theorem forget_map_drinfeldMorphism_ofBraided (X : C) :
    (Center.forget C).map ((drinfeldIso ((Center.ofBraided C).obj X)).hom) = (drinfeldIso X).hom := by
  rw [drinfeldIso_hom, drinfeldIso_hom]
  simp only [Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
    forget_map_associator_inv, forget_map_rightUnitor_inv, forget_map_leftUnitor_hom]
  rfl

variable [PivotalStructure C]

/-- The functor `Center.ofBraided C` sends the twist of the pivotal structure of a braided pivotal
category to the twist of the pivotal structure of its Drinfeld centre. -/
theorem map_pivotalTwist_ofBraided (X : C) :
    (Center.ofBraided C).map ((pivotalTwist C pivotalIso pivotalIso_naturality).hom.app X) =
      (pivotalTwist (Center C) pivotalIso pivotalIso_naturality).hom.app
        ((Center.ofBraided C).obj X) := by
  apply (Center.forget _).map_injective
  have h := congrArg (Center.forget C).map
    (pivotalTwist_hom_app_comp_drinfeldMorphism (Center C) ((Center.ofBraided C).obj X))
  rw [Functor.map_comp, forget_map_drinfeldMorphism_ofBraided] at h
  exact (cancel_mono ((drinfeldIso X).hom)).mp
    ((pivotalTwist_hom_app_comp_drinfeldMorphism C X).trans h.symm)

end Twist

section Factorization

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

/-- **The Drinfeld centre of a modular category is the product of the category with itself.**
Let `C` be a modular category over a field `k`, for a twist `θ`.  Suppose that the Drinfeld
centre of `C` is a pre-modular category whose simple objects have only scalar endomorphisms,
for a twist `θZ` that restricts to `θ` along `Center.ofBraided C`.  Then the functor
`(X, Y) ↦ (X, c_{X,–}) ⊗ (Y, c_{–,Y}⁻¹)` from `C × C` exhibits the centre as the Deligne
product of `C` with itself (Müger, Theorem 7.10): the image of `Center.ofBraided C` is a modular
subcategory of the centre, its centralizer is the image of `CatLib.FusionCenter.reverseBraided (A := C)`, and a
pre-modular category is the product of a modular subcategory and its centralizer. -/
theorem isDeligneProduct_ofBraided_ofReverseBraided
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (θZ : 𝟭 (Center C) ≅ 𝟭 (Center C)) (hZ : IsPremodular k θZ)
    (hsplit : ∀ W : Center C, Simple W → Function.Bijective (algebraMap k (End W)))
    (hθ : ∀ X : C, (Center.ofBraided C).map (θ.hom.app X) = θZ.hom.app ((Center.ofBraided C).obj X)) :
    IsDeligneProduct k ((Center.ofBraided C).prod (CatLib.FusionCenter.reverseBraided (A := C)) ⋙ tensor (Center C)) := by
  classical
  have hF : AdmitsFusion k C := hC.1.1
  have hFZ : AdmitsFusion k (Center C) := hZ.1
  have hbi : HasBinaryBiproducts C := by
    have := AdmitsLocallyFinite.hasFiniteBiproducts k C
    exact hasBinaryBiproducts_of_finite_biproducts C
  have hic : IsIdempotentComplete C := by
    obtain ⟨a, ha⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
    exact Idempotents.isIdempotentComplete_of_abelian C
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  have := faithful_ofReverseBraided (C := C)
  have := full_ofReverseBraided (C := C)
  have := additive_ofReverseBraided (C := C)
  have := linear_ofReverseBraided (C := C) k
  let K : ObjectProperty (Center C) := (Center.ofBraided C).essImage
  have hKfus : IsThickMonoidal K := isThickMonoidal_essImage (Center.ofBraided C)
  have hKdual : ∀ W : Center C, K W → K Wᘁ := fun W hW =>
    essImage_rightDual (Center.ofBraided C) hW
  let _ := K.rightRigidFullSubcategory hKdual
  -- the equivalence of `C` with the image of `Center.ofBraided C`
  let I₀ : C ⥤ K.FullSubcategory := K.lift (Center.ofBraided C) (Center.ofBraided C).obj_mem_essImage
  let hI₀m : I₀.Monoidal := SubcategoryLift.monoidal K (Center.ofBraided C) _
  let hI₀b : I₀.Braided :=
    { hI₀m with
      braided := fun X Y => by
        ext
        exact congrArg Center.Hom.f (μ_comp_map_braiding_ofBraided X Y) }
  have hI₀a : I₀.Additive := SubcategoryLift.additive K (Center.ofBraided C) _
  have hI₀l : I₀.Linear k := SubcategoryLift.linear K (Center.ofBraided C) _
  have hI₀f : I₀.Faithful := inferInstance
  have hI₀u : I₀.Full := inferInstance
  have hI₀e : I₀.EssSurj := ⟨fun W => ⟨W.property.witness, ⟨K.isoMk W.property.getIso⟩⟩⟩
  have hI₀eq : I₀.IsEquivalence := { }
  have hrib : PreservesTwist I₀ θ (restrictTwist K θZ) := fun X => by
    ext
    exact congrArg Center.Hom.f (hθ X)
  have hmod : IsModular k (restrictTwist K θZ) :=
    (isModular_iff_of_preservesTwist k I₀ hrib).mp hC
  -- the block of the S-matrix of the centre on the image of `Center.ofBraided C` is invertible
  have hfin : Finite (SimpleClass (Center C)) := SimpleClass.finite_of_admits k _
  let _ : Fintype (SimpleClass (Center C)) := Fintype.ofFinite _
  let Kf : Finset (SimpleClass (Center C)) := Finset.univ.filter fun a => K a.rep
  have hKf : ∀ a, a ∈ Kf ↔ K a.rep := fun a => by simp [Kf]
  have hKdet := (isModular_restrictTwist_iff_isUnit_det k θZ K hKdual hZ Kf hKf).mp hmod
  have hD := isDeligneProduct_tensor_centralizer k θZ hZ hsplit K Kf hKf hKdet
  -- the equivalence of `C` with the centralizer of the image of `Center.ofBraided C`
  have hcent : ∀ Y : C, braidedCentralizer K ((CatLib.FusionCenter.reverseBraided (A := C)).obj Y) := fun Y => by
    rw [centralizer_essImage_ofBraided]
    exact (CatLib.FusionCenter.reverseBraided (A := C)).obj_mem_essImage Y
  let J₀ : C ⥤ (braidedCentralizer K).FullSubcategory := (braidedCentralizer K).lift (CatLib.FusionCenter.reverseBraided (A := C)) hcent
  have hJ₀a : J₀.Additive := SubcategoryLift.additive (braidedCentralizer K) (CatLib.FusionCenter.reverseBraided (A := C)) _
  have hJ₀l : J₀.Linear k := SubcategoryLift.linear (braidedCentralizer K) (CatLib.FusionCenter.reverseBraided (A := C)) _
  have hJ₀f : J₀.Faithful := inferInstance
  have hJ₀u : J₀.Full := inferInstance
  have hJ₀e : J₀.EssSurj := ⟨fun W => by
    have hW : (CatLib.FusionCenter.reverseBraided (A := C)).essImage W.obj := by
      rw [← centralizer_essImage_ofBraided]
      exact W.property
    exact ⟨hW.witness, ⟨(braidedCentralizer K).isoMk hW.getIso⟩⟩⟩
  exact hD.prod_comp k I₀ J₀

end Factorization

end Center

end CatLib.TensorCategory
