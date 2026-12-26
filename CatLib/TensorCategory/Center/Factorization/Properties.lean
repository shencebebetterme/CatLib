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

namespace DrinfeldCenter

/-! ### The two embeddings and their images -/

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The images of `ofBraided C` and of `ofReverseBraided C` centralize each other. -/
theorem centralize_ofBraided_ofReverseBraided (X Y : C) :
    Centralize ((ofBraided C).obj X) ((ofReverseBraided C).obj Y) :=
  ((centralize_obj_ofBraided_iff ((ofReverseBraided C).obj Y) X).mpr rfl).symm

/-- The objects of the Drinfeld centre that centralize the essential image of `ofBraided C` are
those of the essential image of `ofReverseBraided C` (Müger, Proposition 7.3). -/
theorem centralizer_essImage_ofBraided :
    centralizer (ofBraided C).essImage = (ofReverseBraided C).essImage := by
  funext Y
  apply propext
  rw [centralizer_essImage_ofBraided_iff]
  constructor
  · intro h
    have comm : ∀ U : C, 𝟙 ((forget C).obj Y) ▷ U ≫ (halfBraiding Y U).hom =
        (halfBraiding ((ofReverseBraided C).obj ((forget C).obj Y)) U).hom ≫
          U ◁ 𝟙 ((forget C).obj Y) := fun U => by
      change 𝟙 ((forget C).obj Y) ▷ U ≫ (halfBraiding Y U).hom =
        (β_ U ((forget C).obj Y)).inv ≫ U ◁ 𝟙 ((forget C).obj Y)
      rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id, h U]
    let f : (ofReverseBraided C).obj ((forget C).obj Y) ⟶ Y := homMk (𝟙 _) comm
    have hf : IsIso ((forget C).map f) := by
      change IsIso (𝟙 ((forget C).obj Y))
      infer_instance
    have : IsIso f := isIso_of_reflects_iso f (forget C)
    exact ⟨(forget C).obj Y, ⟨asIso f⟩⟩
  · rintro ⟨V, ⟨e⟩⟩ U
    have h1 := halfBraiding_comm e.hom U
    have h2 : IsIso ((forget C).map e.hom) := inferInstance
    change (forget C).map e.hom ▷ U ≫ (halfBraiding Y U).hom =
      (β_ U V).inv ≫ U ◁ (forget C).map e.hom at h1
    rw [← cancel_epi ((forget C).map e.hom ▷ U), h1]
    exact (BraidedCategory.braiding_inv_naturality_left _ _).symm

/-- The functor `ofBraided C` is braided: its tensorator intertwines the image of the braiding
of `C` with the braiding of the centre. -/
theorem μ_comp_map_braiding_ofBraided (X Y : C) :
    Functor.LaxMonoidal.μ (ofBraided C) X Y ≫ (ofBraided C).map (β_ X Y).hom =
      (β_ ((ofBraided C).obj X) ((ofBraided C).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (ofBraided C) Y X := by
  apply hom_ext
  change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The functor `ofReverseBraided C` is braided for the reversed braiding of `C`: its tensorator
intertwines the image of the inverse braiding `c_{Y,X}⁻¹` of `C` with the braiding of the
centre. -/
theorem μ_comp_map_braiding_ofReverseBraided (X Y : C) :
    Functor.LaxMonoidal.μ (ofReverseBraided C) X Y ≫ (ofReverseBraided C).map (β_ Y X).inv =
      (β_ ((ofReverseBraided C).obj X) ((ofReverseBraided C).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (ofReverseBraided C) Y X := by
  apply hom_ext
  change 𝟙 _ ≫ (β_ Y X).inv = (β_ Y X).inv ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The functor `(X, Y) ↦ (X, c_{X,–}) ⊗ (Y, c_{–,Y}⁻¹)` from `C × C` to the Drinfeld centre of a
braided category `C` is braided, when the first factor carries the braiding of `C` and the
second factor the reversed braiding. -/
theorem isProdBraided_ofBraided_ofReverseBraided :
    @IsProdBraided C _ _ _ C _ _ (reverseBraiding C) (DrinfeldCenter C) _ _ _
      ((ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)) _ :=
  @isProdBraided_prod_comp_tensor (DrinfeldCenter C) _ _ _ C _ _ _ C _ _ (reverseBraiding C)
    (ofBraided C) (ofReverseBraided C)
    { toMonoidal := ofBraidedMonoidal C
      braided := μ_comp_map_braiding_ofBraided }
    (@Functor.Braided.mk C _ _ (reverseBraiding C) (DrinfeldCenter C) _ _ _
      (ofReverseBraided C) (ofReverseBraidedMonoidal C) μ_comp_map_braiding_ofReverseBraided)
    centralize_ofBraided_ofReverseBraided

end Braided

section Functors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The functor `ofReverseBraided C` is faithful. -/
theorem faithful_ofReverseBraided : (ofReverseBraided C).Faithful :=
  @CatLib.TensorCategory.faithful_ofBraided C _ _ (reverseBraiding C)

/-- The functor `ofReverseBraided C` is full. -/
theorem full_ofReverseBraided : (ofReverseBraided C).Full :=
  @CatLib.TensorCategory.full_ofBraided C _ _ (reverseBraiding C)

variable [Preadditive C] [MonoidalPreadditive C]

/-- The functor `ofReverseBraided C` is additive. -/
theorem additive_ofReverseBraided : (ofReverseBraided C).Additive where
  map_add {_ _ f g} :=
    hom_ext (forget_map_add ((ofReverseBraided C).map f) ((ofReverseBraided C).map g)).symm

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The functor `ofReverseBraided C` is linear. -/
theorem linear_ofReverseBraided :
    have := additive_ofReverseBraided (C := C)
    (ofReverseBraided C).Linear k :=
  have := additive_ofReverseBraided (C := C)
  { map_smul := fun f r =>
      hom_ext (forget_map_smul k r ((ofReverseBraided C).map f)).symm }

end Functors

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- The forgetful functor sends the Drinfeld morphism of `(X, c_{X,–})`, an object of the
Drinfeld centre, to the Drinfeld morphism of `X`. -/
theorem forget_map_drinfeldMorphism_ofBraided (X : C) :
    (forget C).map (drinfeldMorphism ((ofBraided C).obj X)) = drinfeldMorphism X := by
  unfold drinfeldMorphism
  simp only [Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
    forget_map_associator_inv, forget_map_rightUnitor_inv, forget_map_leftUnitor_hom]
  rfl

variable [PivotalStructure C]

/-- The functor `ofBraided C` sends the twist of the pivotal structure of a braided pivotal
category to the twist of the pivotal structure of its Drinfeld centre. -/
theorem map_pivotalTwist_ofBraided (X : C) :
    (ofBraided C).map ((pivotalTwist C pivotalIso pivotalIso_naturality).hom.app X) =
      (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app
        ((ofBraided C).obj X) := by
  apply hom_ext
  have h := congrArg (forget C).map
    (pivotalTwist_hom_app_comp_drinfeldMorphism (DrinfeldCenter C) ((ofBraided C).obj X))
  rw [Functor.map_comp, forget_map_drinfeldMorphism_ofBraided] at h
  exact (cancel_mono (drinfeldMorphism X)).mp
    ((pivotalTwist_hom_app_comp_drinfeldMorphism C X).trans h.symm)

end Twist

section Factorization

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

/-- **The Drinfeld centre of a modular category is the product of the category with itself.**
Let `C` be a modular category over a field `k`, for a twist `θ`.  Suppose that the Drinfeld
centre of `C` is a pre-modular category whose simple objects have only scalar endomorphisms,
for a twist `θZ` that restricts to `θ` along `ofBraided C`.  Then the functor
`(X, Y) ↦ (X, c_{X,–}) ⊗ (Y, c_{–,Y}⁻¹)` from `C × C` exhibits the centre as the Deligne
product of `C` with itself (Müger, Theorem 7.10): the image of `ofBraided C` is a modular
subcategory of the centre, its centralizer is the image of `ofReverseBraided C`, and a
pre-modular category is the product of a modular subcategory and its centralizer. -/
theorem isDeligneProduct_ofBraided_ofReverseBraided
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (θZ : 𝟭 (DrinfeldCenter C) ≅ 𝟭 (DrinfeldCenter C)) (hZ : IsPremodular k θZ)
    (hsplit : ∀ W : DrinfeldCenter C, Simple W → Function.Bijective (algebraMap k (End W)))
    (hθ : ∀ X : C, (ofBraided C).map (θ.hom.app X) = θZ.hom.app ((ofBraided C).obj X)) :
    IsDeligneProduct k ((ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)) := by
  classical
  have hF : AdmitsFusion k C := hC.1.1
  have hFZ : AdmitsFusion k (DrinfeldCenter C) := hZ.1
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
  let K : ObjectProperty (DrinfeldCenter C) := (ofBraided C).essImage
  have hKfus : IsThickMonoidal K := isThickMonoidal_essImage (ofBraided C)
  have hKdual : ∀ W : DrinfeldCenter C, K W → K Wᘁ := fun W hW =>
    essImage_rightDual (ofBraided C) hW
  let _ := K.rightRigidFullSubcategory hKdual
  -- the equivalence of `C` with the image of `ofBraided C`
  let I₀ : C ⥤ K.FullSubcategory := K.lift (ofBraided C) (ofBraided C).obj_mem_essImage
  let hI₀m : I₀.Monoidal := SubcategoryLift.monoidal K (ofBraided C) _
  let hI₀b : I₀.Braided :=
    { hI₀m with
      braided := fun X Y => by
        ext
        exact μ_comp_map_braiding_ofBraided X Y }
  have hI₀a : I₀.Additive := SubcategoryLift.additive K (ofBraided C) _
  have hI₀l : I₀.Linear k := SubcategoryLift.linear K (ofBraided C) _
  have hI₀f : I₀.Faithful := inferInstance
  have hI₀u : I₀.Full := inferInstance
  have hI₀e : I₀.EssSurj := ⟨fun W => ⟨W.property.witness, ⟨K.isoMk W.property.getIso⟩⟩⟩
  have hI₀eq : I₀.IsEquivalence := { }
  have hrib : PreservesTwist I₀ θ (restrictTwist K θZ) := fun X => by
    ext
    exact hθ X
  have hmod : IsModular k (restrictTwist K θZ) :=
    (isModular_iff_of_preservesTwist k I₀ hrib).mp hC
  -- the block of the S-matrix of the centre on the image of `ofBraided C` is invertible
  have hfin : Finite (SimpleClass (DrinfeldCenter C)) := SimpleClass.finite_of_admits k _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  let Kf : Finset (SimpleClass (DrinfeldCenter C)) := Finset.univ.filter fun a => K a.rep
  have hKf : ∀ a, a ∈ Kf ↔ K a.rep := fun a => by simp [Kf]
  have hKdet := (isModular_restrictTwist_iff_isUnit_det k θZ K hKdual hZ Kf hKf).mp hmod
  have hD := isDeligneProduct_tensor_centralizer k θZ hZ hsplit K Kf hKf hKdet
  -- the equivalence of `C` with the centralizer of the image of `ofBraided C`
  have hcent : ∀ Y : C, centralizer K ((ofReverseBraided C).obj Y) := fun Y => by
    rw [centralizer_essImage_ofBraided]
    exact (ofReverseBraided C).obj_mem_essImage Y
  let J₀ : C ⥤ (centralizer K).FullSubcategory := (centralizer K).lift (ofReverseBraided C) hcent
  have hJ₀a : J₀.Additive := SubcategoryLift.additive (centralizer K) (ofReverseBraided C) _
  have hJ₀l : J₀.Linear k := SubcategoryLift.linear (centralizer K) (ofReverseBraided C) _
  have hJ₀f : J₀.Faithful := inferInstance
  have hJ₀u : J₀.Full := inferInstance
  have hJ₀e : J₀.EssSurj := ⟨fun W => by
    have hW : (ofReverseBraided C).essImage W.obj := by
      rw [← centralizer_essImage_ofBraided]
      exact W.property
    exact ⟨hW.witness, ⟨(centralizer K).isoMk hW.getIso⟩⟩⟩
  exact hD.prod_comp k I₀ J₀

end Factorization

end DrinfeldCenter

end CatLib.TensorCategory
