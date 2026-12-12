module

public import CatLib.TQFT.HandleSewing

/-!
# The coevaluation basis of the torus

A simple object `X` contributes the line `Hom(𝟙,X ⊗ Xᘁ) ≃ₗ[k] k`.
Its distinguished generator is the cup itself. Hence the torus block
has a basis indexed by simple classes, independent of any braiding.
See Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§§3.1 and 5.5, for the handle and simple-color coordinates.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib.ModularFunctor
set_option backward.isDefEq.respectTransparency false

section Cup
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (split : IsSplit k C) (X D : C) [Simple X] [ExactPairing X D]

/-- Schur's lemma followed by the right bend identifies a split simple's
cup space with `k` for any pairing `X ⊣ D`. -/
def cupLine : k ≃ₗ[k] (𝟙_ C ⟶ X ⊗ D) :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End X)) (split X)).toLinearEquiv ≪≫ₗ
    End.linearEquiv ≪≫ₗ (Semisimple.bendLast k X D X).symm

/-- The generator has coefficient one, with no additional loop factor. -/
theorem cupLine_one : cupLine k split X D 1 = η_ X D := by
  unfold cupLine
  simp only [LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply, map_one]
  rw [LinearEquiv.symm_apply_eq]
  have h := tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight (Y' := D) (𝟙 X)
  rw [id_whiskerRight, Category.comp_id, Category.comp_id] at h
  change 𝟙 X = ((λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X D X).symm (η_ X D)) ≫ 𝟙 X
  rw [h, Category.comp_id, Iso.inv_hom_id]

end Cup

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "S" => SimpleClass C
local notation "H" => handle k C
local notation "V" => (fun i : S => SimpleClass.rep i ⊗ (SimpleClass.rep i)ᘁ)

/-- The state `ηᵢ ≫ ιᵢ` of the torus colored by the simple `i`.
The right unitor puts it in the chosen bracketing `H ⊗ 𝟙`. -/
def torusState (i : S) : block k C 1 [] :=
  η_ i.rep (i.repᘁ) ≫ biproduct.ι V i ≫ (ρ_ H).inv

/-- On the empty sphere the positive crossing is a crossing with `𝟙`.
Only the change from `X ⊗ (Xᘁ ⊗ 𝟙)` to `(X ⊗ Xᘁ) ⊗ 𝟙` remains. -/
theorem pairToFront_empty [BraidedCategory C] (X : C) :
    (pairToFront k C 0 [] X).hom =
      X ◁ (ρ_ (Xᘁ : C)).hom ≫ (ρ_ (X ⊗ (Xᘁ : C))).inv := by
  change 𝟙 _ ≫ ((𝟙 _ ≫ (λ_ (X ⊗ (Xᘁ : C) ⊗ 𝟙_ C)).inv) ≫
      (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (X ⊗ (Xᘁ : C) ⊗ 𝟙_ C))) ≫
      (𝟙_ C) ◁ (X ◁ (ρ_ (Xᘁ : C)).hom) ≫
      (β_ (𝟙_ C) (X ⊗ (Xᘁ : C))).hom = _
  simp only [braiding_tensorUnit_left, tensorHom_id, id_whiskerRight,
    Category.id_comp, Category.comp_id, ← leftUnitor_inv_naturality_assoc,
    Iso.inv_hom_id_assoc]

/-- Self-sewing a twice-marked sphere carrying the coevaluation gives
the unscaled torus vector of the same color. -/
theorem handleSewing_cup [BraidedCategory C] (i : S) :
    handleSewing k C 0 [] (DirectSum.lof k S (fun j : S =>
        block k C 0 [j.rep, (j.repᘁ : C)]) i
      (η_ i.rep (i.repᘁ) ≫ i.rep ◁ (ρ_ (i.repᘁ : C)).inv)) = torusState k C i := by
  refine (handleSewing_lof k C 0 [] i
    (η_ i.rep (i.repᘁ) ≫ i.rep ◁ (ρ_ (i.repᘁ : C)).inv)).trans ?_
  rw [pairToFront_empty]
  change (_ ≫ _) ≫ _ ≫ (biproduct.ι V i ▷ (𝟙_ C)) ≫ 𝟙 _ = _
  simp only [torusState, Category.comp_id, Category.assoc, ← rightUnitor_inv_naturality,
    ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  rfl

/-- Coordinates of the torus block in a split fusion category. Each component
projects onto `Xᵢ ⊗ Xᵢᘁ`, bends to `End(Xᵢ)`, and reads off the scalar. -/
def torusCoordinatesOfSplit (split : IsSplit k C) :
    block k C 1 [] ≃ₗ[k] (S → k) :=
  Linear.homCongr k (Iso.refl (𝟙_ C)) (ρ_ H) ≪≫ₗ
  mappedBiproductComponents k (𝟭 C) V (𝟙_ C) ≪≫ₗ
  LinearEquiv.piCongrRight fun i : S => (cupLine k split i.rep (i.repᘁ : C)).symm

/-- A cup inserted in its handle summand is exactly the corresponding basis vector. -/
theorem torusCoordinatesOfSplit_state (split : IsSplit k C) (i : S) :
    torusCoordinatesOfSplit k C split (torusState k C i) = Pi.single i 1 := by
  funext j
  change (cupLine k split j.rep (j.repᘁ : C)).symm
      (((𝟙 (𝟙_ C) ≫ torusState k C i) ≫ (ρ_ H).hom) ≫ biproduct.π V j) =
    (Pi.single i 1 : S → k) j
  simp only [torusState, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
  by_cases h : j = i
  · subst j
    rw [biproduct.ι_π_self, Category.comp_id, LinearEquiv.symm_apply_eq,
      Pi.single_eq_same, cupLine_one]
  · rw [biproduct.ι_π_ne _ (Ne.symm h), comp_zero, map_zero, Pi.single_eq_of_ne h]

variable [IsAlgClosed k]

/-- For algebraically closed `k`, cut the torus into its simple-color lines. -/
def torusCoordinates : block k C 1 [] ≃ₗ[k] (S → k) :=
  torusCoordinatesOfSplit k C (split_of_isAlgClosed C k)

/-- The inverse coordinate map sends the delta function to the inserted cup. -/
theorem torusCoordinates_symm_single (i : S) :
    (torusCoordinates k C).symm (Pi.single i 1) = torusState k C i := by
  rw [LinearEquiv.symm_apply_eq]
  exact (torusCoordinatesOfSplit_state k C (split_of_isAlgClosed C k) i).symm

/-- The simple colors form a basis of the unpunctured torus. -/
def torusBasis : Module.Basis S k (block k C 1 []) :=
  (Pi.basisFun k S).map (torusCoordinates k C).symm

/-- The basis vector of color `i` is the coevaluation followed by the `i`-th inclusion. -/
theorem torusBasis_apply (i : S) : torusBasis k C i = torusState k C i := by
  rw [torusBasis, Module.Basis.map_apply, Pi.basisFun_apply, torusCoordinates_symm_single]

/-- The state-space dimension of the torus is the number of simple classes. -/
theorem torus_finrank : Module.finrank k (block k C 1 []) = Fintype.card S := by
  rw [(torusCoordinates k C).finrank_eq, Module.finrank_pi]

end CatLib.ModularFunctor
