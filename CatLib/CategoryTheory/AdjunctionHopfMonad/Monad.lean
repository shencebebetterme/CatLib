/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The monad of a monoidal adjunction is a Hopf monad, quasitriangular when the source of the right
adjoint is braided.
-/
public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Free
public import CatLib.CategoryTheory.AdjunctionHopfMonad.Fusion
public import CatLib.CategoryTheory.Monoidal.Bimonad.BraidedComparison

@[expose] public section
/-!
# The Hopf monad of a monoidal adjunction

Let `F ⊣ U` be a monoidal adjunction with `U : D ⥤ C` strong monoidal. Then `U F` with the
composite opmonoidal structure is a bimonad, a Hopf monad when `D` is rigid, and when `D` is
braided the family `R_{X,Y} = δ ∘ U(β) ∘ μ ∘ (η ⊗ η)` is an R-matrix.

* `CatLib.Bimonad.ofAdjunction`, `CategoryTheory.Adjunction.isHopfMonad_toMonad`.
* `CategoryTheory.Adjunction.braidingRMatrix`, `braidingMatrix`, `braidedComparison`.
-/

open CategoryTheory MonoidalCategory CatLib.Bimonad

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal]

section Braiding

variable [BraidedCategory D]

omit [F.OplaxMonoidal] in
/-- The image of a braiding, read through the monoidal structure of a functor. -/
noncomputable def mapBraiding (U : D ⥤ C) [U.Monoidal] (A B : D) :
    U.obj A ⊗ U.obj B ⟶ U.obj B ⊗ U.obj A :=
  μ U A B ≫ U.map (β_ A B).hom ≫ δ U B A

omit [F.OplaxMonoidal] in
/-- The image of a braiding is natural. -/
theorem mapBraiding_natural {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B') :
    (U.map f ⊗ₘ U.map g) ≫ mapBraiding U A' B' =
      mapBraiding U A B ≫ (U.map g ⊗ₘ U.map f) := by
  rw [mapBraiding, mapBraiding, μ_natural_assoc, ← U.map_comp_assoc,
    BraidedCategory.braiding_naturality, U.map_comp_assoc, Category.assoc, Category.assoc,
    δ_natural]

omit [F.OplaxMonoidal] in
/-- The image of the hexagon for a tensor product on the left. -/
theorem mapBraiding_tensor_left (A B E : D) :
    μ U A B ▷ U.obj E ≫ mapBraiding U (A ⊗ B) E ≫ U.obj E ◁ δ U A B =
      (α_ _ _ _).hom ≫ U.obj A ◁ mapBraiding U B E ≫ (α_ _ _ _).inv ≫
        mapBraiding U A E ▷ U.obj B ≫ (α_ _ _ _).hom := by
  rw [mapBraiding, mapBraiding, mapBraiding, BraidedCategory.braiding_tensor_left_hom,
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ, Category.comp_id]

omit [F.OplaxMonoidal] in
/-- The image of the hexagon for a tensor product on the right. -/
theorem mapBraiding_tensor_right (A B E : D) :
    U.obj A ◁ μ U B E ≫ mapBraiding U A (B ⊗ E) ≫ δ U B E ▷ U.obj A =
      (α_ _ _ _).inv ≫ mapBraiding U A B ▷ U.obj E ≫ (α_ _ _ _).hom ≫
        U.obj B ◁ mapBraiding U A E ≫ (α_ _ _ _).inv := by
  rw [mapBraiding, mapBraiding, mapBraiding, BraidedCategory.braiding_tensor_right_hom,
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_associator]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ, Category.comp_id]

omit [BraidedCategory D] in
/-- Regrouping of three maps around two exchanges, tensor product on the left. -/
theorem mapBraiding_regroup_left {X X' Y Y' E E' : C} (a : X ⟶ X') (b : Y ⟶ Y') (c : E ⟶ E')
    (r : Y' ⊗ E' ⟶ E' ⊗ Y') (s : X' ⊗ E' ⟶ E' ⊗ X') :
    (a ⊗ₘ b) ▷ E ≫ (X' ⊗ Y') ◁ c ≫ (α_ _ _ _).hom ≫ X' ◁ r ≫ (α_ _ _ _).inv ≫ s ▷ Y' ≫
        (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ X ◁ ((b ⊗ₘ c) ≫ r) ≫ (α_ _ _ _).inv ≫ (a ▷ E' ≫ s) ▷ Y' ≫
        (α_ _ _ _).hom := by
  rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← associator_naturality_left_assoc]
  simp [tensorHom_def]

omit [BraidedCategory D] in
/-- Regrouping of three maps around two exchanges, tensor product on the right. -/
theorem mapBraiding_regroup_right {X X' Y Y' E E' : C} (a : X ⟶ X') (b : Y ⟶ Y') (c : E ⟶ E')
    (r : X' ⊗ Y' ⟶ Y' ⊗ X') (s : X' ⊗ E' ⟶ E' ⊗ X') :
    X ◁ (b ⊗ₘ c) ≫ a ▷ (Y' ⊗ E') ≫ (α_ _ _ _).inv ≫ r ▷ E' ≫ (α_ _ _ _).hom ≫ Y' ◁ s ≫
        (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ ((a ⊗ₘ b) ≫ r) ▷ E ≫ (α_ _ _ _).hom ≫ Y' ◁ (X' ◁ c ≫ s) ≫
        (α_ _ _ _).inv := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
  simp [tensorHom_def']

/-- The family `X ⊗ Y ⟶ UFY ⊗ UFX` of a monoidal adjunction with braided target: the units
followed by the image of the braiding. -/
noncomputable def braidingRMatrix (X Y : C) :
    X ⊗ Y ⟶ U.obj (F.obj Y) ⊗ U.obj (F.obj X) :=
  (adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ mapBraiding U (F.obj X) (F.obj Y)

omit [F.OplaxMonoidal] in
/-- The family followed by two counits is the image of the braiding. -/
theorem braidingRMatrix_counit (A B : D) :
    adj.braidingRMatrix (U.obj A) (U.obj B) ≫
        (U.map (adj.counit.app B) ⊗ₘ U.map (adj.counit.app A)) =
      mapBraiding U A B := by
  rw [braidingRMatrix, Category.assoc, ← mapBraiding_natural, tensorHom_comp_tensorHom_assoc,
    adj.right_triangle_components, adj.right_triangle_components, id_tensorHom_id,
    Category.id_comp]
  rfl

omit [F.OplaxMonoidal] in
/-- The family with one counit, on the second factor. -/
theorem braidingRMatrix_counit_right (X : C) (B : D) :
    adj.braidingRMatrix X (U.obj B) ≫ U.map (adj.counit.app B) ▷ U.obj (F.obj X) =
      adj.unit.app X ▷ U.obj B ≫ mapBraiding U (F.obj X) B := by
  rw [braidingRMatrix, Category.assoc, ← tensorHom_id, ← U.map_id (F.obj X),
    ← mapBraiding_natural, tensorHom_comp_tensorHom_assoc, adj.right_triangle_components,
    U.map_id]
  exact congrArg (fun t => t ≫ _)
    ((congrArg (fun t => t ⊗ₘ _) (Category.comp_id _)).trans (tensorHom_id _ _))

omit [F.OplaxMonoidal] in
/-- The family with one counit, on the first factor. -/
theorem braidingRMatrix_counit_left (A : D) (Y : C) :
    adj.braidingRMatrix (U.obj A) Y ≫ U.obj (F.obj Y) ◁ U.map (adj.counit.app A) =
      U.obj A ◁ adj.unit.app Y ≫ mapBraiding U A (F.obj Y) := by
  rw [braidingRMatrix, Category.assoc, ← id_tensorHom, ← U.map_id (F.obj Y),
    ← mapBraiding_natural, tensorHom_comp_tensorHom_assoc, adj.right_triangle_components,
    U.map_id]
  exact congrArg (fun t => t ≫ _)
    ((congrArg (fun t => _ ⊗ₘ t) (Category.comp_id _)).trans (id_tensorHom _ _))

end Braiding

variable [adj.IsMonoidal]

/-- The monad of a monoidal adjunction out of a rigid category is a Hopf monad. -/
theorem isHopfMonad_toMonad [RightRigidCategory D] [LeftRigidCategory D] :
    LeftFusionInvertible adj.toMonad ∧ RightFusionInvertible adj.toMonad := by
  refine ⟨fun X Y => ?_, fun X Y => ?_⟩
  · change IsIso ((U.map (δ F X (U.obj (F.obj Y))) ≫ δ U (F.obj X) (F.obj (U.obj (F.obj Y)))) ≫
      U.obj (F.obj X) ◁ U.map (adj.counit.app (F.obj Y)))
    have := adj.isIso_fusionLeft X (F.obj Y) ((F.obj Y)ᘁ : D)
    rw [Category.assoc, δ_natural_right, ← U.map_comp_assoc]
    infer_instance
  · change IsIso ((U.map (δ F (U.obj (F.obj X)) Y) ≫ δ U (F.obj (U.obj (F.obj X))) (F.obj Y)) ≫
      U.map (adj.counit.app (F.obj X)) ▷ U.obj (F.obj Y))
    have := adj.isIso_fusionRight (F.obj X) (ᘁ(F.obj X)) Y
    rw [Category.assoc, δ_natural_left, ← U.map_comp_assoc]
    infer_instance

variable [BraidedCategory D]

/-- The exchange on the base, obtained by applying the unit on both factors. -/
noncomputable def braidingExchange : Exchange adj.toMonad where
  app := adj.braidingRMatrix
  natural {X Y Z W} f g := by
    change (f ⊗ₘ g) ≫ adj.braidingRMatrix Y W = adj.braidingRMatrix X Z ≫ (U.map (F.map g) ⊗ₘ U.map (F.map f))
    rw [braidingRMatrix, braidingRMatrix, Category.assoc, ← mapBraiding_natural,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, adj.unit_naturality,
      adj.unit_naturality]

/-- The exchange on two free algebras is the image of the braiding in the
source of the right adjoint. Thus the full R-matrix exists without rigidity
of the base or monadicity of the adjunction. -/
noncomputable def braidingMatrix : RMatrix adj.toMonad := by
  refine ⟨adj.braidingExchange, adj.braidingExchange.invertible_iff_free.mpr ?_,
    fun X Y => Eq.symm ?_, adj.braidingExchange.reverse_of_tensor_left (fun X Y E => ?_),
    adj.braidingExchange.forward_of_tensor_right (fun X Y E => ?_)⟩
  · intro X Y
    change IsIso (adj.braidingRMatrix (U.obj (F.obj X)) (U.obj (F.obj Y)) ≫
      (U.map (adj.counit.app (F.obj Y)) ⊗ₘ U.map (adj.counit.app (F.obj X))))
    rw [adj.braidingRMatrix_counit, mapBraiding]
    infer_instance
  · change U.map (F.map (adj.braidingRMatrix X Y)) ≫
        (U.map (δ F (U.obj (F.obj Y)) (U.obj (F.obj X))) ≫ δ U _ _) ≫
          (U.map (adj.counit.app (F.obj Y)) ⊗ₘ U.map (adj.counit.app (F.obj X))) =
      (U.map (δ F X Y) ≫ δ U _ _) ≫ adj.braidingRMatrix (U.obj (F.obj X)) (U.obj (F.obj Y)) ≫
        (U.map (adj.counit.app (F.obj Y)) ⊗ₘ U.map (adj.counit.app (F.obj X)))
    rw [braidingRMatrix_counit, Category.assoc, δ_natural, ← U.map_comp_assoc,
      ← U.map_comp_assoc, Category.assoc, ← adj.map_μ_comp_counit_app_tensor,
      ← F.map_comp_assoc, braidingRMatrix, mapBraiding, Category.assoc, Category.assoc,
      Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id, ← Category.assoc,
      ← adj.unit_app_tensor_comp_map_δ, Category.assoc, ← U.map_comp, Category.assoc,
      Functor.Monoidal.δ_μ_assoc, ← U.map_comp_assoc]
    refine congrArg (fun t => U.map t ≫ δ U (F.obj Y) (F.obj X)) ?_
    rw [F.map_comp, Category.assoc]
    erw [adj.counit_naturality, adj.left_triangle_components_assoc]
  · change adj.braidingRMatrix (X ⊗ Y) E ≫ U.obj (F.obj E) ◁ (U.map (δ F X Y) ≫ δ U _ _) =
      (α_ X Y E).hom ≫ X ◁ adj.braidingRMatrix Y E ≫ (α_ _ _ _).inv ≫
        adj.braidingRMatrix X (U.obj (F.obj E)) ▷ U.obj (F.obj Y) ≫
          (U.map (adj.counit.app (F.obj E)) ▷ U.obj (F.obj X)) ▷ U.obj (F.obj Y) ≫ (α_ _ _ _).hom
    rw [← comp_whiskerRight_assoc, braidingRMatrix_counit_right, braidingRMatrix,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, ← id_tensorHom (U.obj (F.obj E)) (U.map _),
      ← U.map_id (F.obj E), ← reassoc_of% (mapBraiding_natural (U := U) (δ F X Y) (𝟙 (F.obj E))),
      U.map_id, tensorHom_comp_tensorHom_assoc]
    erw [Category.comp_id]
    rw [adj.unit_app_tensor_comp_map_δ, tensorHom_def, comp_whiskerRight, Category.assoc,
      Category.assoc, ← whisker_exchange_assoc, mapBraiding_tensor_left]
    exact mapBraiding_regroup_left (adj.unit.app X) (adj.unit.app Y) (adj.unit.app E) _ _
  · change adj.braidingRMatrix X (Y ⊗ E) ≫ (U.map (δ F Y E) ≫ δ U _ _) ▷ U.obj (F.obj X) =
      (α_ X Y E).inv ≫ adj.braidingRMatrix X Y ▷ E ≫ (α_ _ _ _).hom ≫
        U.obj (F.obj Y) ◁ adj.braidingRMatrix (U.obj (F.obj X)) E ≫
          U.obj (F.obj Y) ◁ U.obj (F.obj E) ◁ U.map (adj.counit.app (F.obj X)) ≫ (α_ _ _ _).inv
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, braidingRMatrix_counit_left, braidingRMatrix,
      comp_whiskerRight, Category.assoc, ← tensorHom_id (U.map _) (U.obj (F.obj X)),
      ← U.map_id (F.obj X), ← reassoc_of% (mapBraiding_natural (U := U) (𝟙 (F.obj X)) (δ F Y E)),
      U.map_id, tensorHom_comp_tensorHom_assoc]
    erw [Category.comp_id]
    rw [adj.unit_app_tensor_comp_map_δ, tensorHom_def', MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Category.assoc, whisker_exchange_assoc, mapBraiding_tensor_right]
    exact mapBraiding_regroup_right (adj.unit.app X) (adj.unit.app Y) (adj.unit.app E) _ _

set_option backward.isDefEq.respectTransparency false

/-- The comparison to modules, with its original monoidal constraints, is braided. -/
@[instance_reducible] noncomputable def braidedComparison :
    letI := adj.braidingMatrix.braiding
    (Monad.comparison adj).Braided := by
  letI := adj.braidingMatrix.braiding
  refine { comparisonMonoidal adj with braided := ?_ }
  intro M N
  apply Monad.Algebra.Hom.ext
  apply (cancel_mono (δ U N M)).mp
  change (μ U M N ≫ U.map (β_ M N).hom) ≫ _ =
    (_ ≫ μ U N M) ≫ _
  rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  exact (adj.braidingRMatrix_counit M N).symm

/-- For a monadic adjunction, transport along the comparison equivalence
and restriction of the braiding to free algebras yield the same exchange. -/
theorem comparisonMatrix_eq [(Monad.comparison adj).IsEquivalence] :
    (comparisonMatrix adj).R = adj.braidingMatrix.R := by
  let := (comparisonMatrix adj).braiding
  let := comparisonBraided adj
  ext X Y
  have h := congrArg Monad.Algebra.Hom.f
    (Functor.LaxBraided.braided (F := Monad.comparison adj) (F.obj X) (F.obj Y))
  change μ U _ _ ≫ U.map (β_ (F.obj X) (F.obj Y)).hom =
    (comparisonMatrix adj).R.sharp.app (adj.toMonad.free.obj X) (adj.toMonad.free.obj Y) ≫
      μ U _ _ at h
  have e := h =≫ δ U (F.obj Y) (F.obj X)
  erw [Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id] at e
  change (comparisonMatrix adj).R.app X Y = adj.braidingRMatrix X Y
  rw [braidingRMatrix, mapBraiding, e]
  exact (congrArg (fun t => t.app X Y) (comparisonMatrix adj).R.sharp_flat).symm

end CategoryTheory.Adjunction
