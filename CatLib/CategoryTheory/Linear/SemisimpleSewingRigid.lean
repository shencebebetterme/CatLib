module

public import CatLib.CategoryTheory.Linear.SemisimpleSewing
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-!
# Sewing two invariant tensors along a simple label

The left block is `𝟙 ⟶ A ⊗ Sᘁ` and the right block is `𝟙 ⟶ S ⊗ B`.
Bending their last strands identifies sewing with composition through `S`.
The interchange of the two vector-space factors is external to the category.
No braiding or pivotal structure is used.

See Bakalov and Kirillov, *Lectures on Tensor Categories and Modular
Functors*, §5.4, for the factorization of a separating cut.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct DirectSum

variable (k : Type*) [Field k] {C : Type*} [Category* C]

section Bending
variable [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (X D : C) [ExactPairing X D] (A : C)

/-- Bend the last strand down, using `D ⊗ X ⟶ 𝟙`. -/
def bendLast : (𝟙_ C ⟶ A ⊗ D) ≃ₗ[k] (X ⟶ A) :=
  (tensorRightHomLinearEquiv k (𝟙_ C) X D A).symm ≪≫ₗ Linear.homCongr k (λ_ X) (Iso.refl A)

theorem bendLast_apply (f : 𝟙_ C ⟶ A ⊗ D) :
    bendLast k X D A f =
      (λ_ X).inv ≫ f ▷ X ≫ (α_ A D X).hom ≫ A ◁ ε_ X D ≫ (ρ_ A).hom := by
  simp [bendLast, Linear.homCongr_apply, tensorRightHomLinearEquiv, tensorRightHomEquiv]

theorem bendLast_symm_postcomp {Z : C} (f : X ⟶ A) (a : A ⟶ Z) :
    (bendLast k X D Z).symm (f ≫ a) = (bendLast k X D A).symm f ≫ a ▷ D := by
  change tensorRightHomEquiv (𝟙_ C) X D Z ((λ_ X).hom ≫ (f ≫ a) ≫ 𝟙 Z) =
    tensorRightHomEquiv (𝟙_ C) X D A ((λ_ X).hom ≫ f ≫ 𝟙 A) ≫ a ▷ D
  rw [Category.comp_id, Category.comp_id, ← Category.assoc, tensorRightHomEquiv_naturality]

theorem bendLast_postcomp {Z : C} (f : 𝟙_ C ⟶ A ⊗ D) (a : A ⟶ Z) :
    bendLast k X D Z (f ≫ a ▷ D) = bendLast k X D A f ≫ a := by
  apply (bendLast k X D Z).symm.injective
  rw [LinearEquiv.symm_apply_apply, bendLast_symm_postcomp, LinearEquiv.symm_apply_apply]

end Bending

variable [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] (split : IsSplit k C) {A A' B B' : C}

/-- Both blocks, summed over the cut label `i` with the dual on the left. -/
abbrev CutBlocks (A B : C) :=
  ⨁ i : SimpleClass C, (𝟙_ C ⟶ A ⊗ (i.repᘁ : C)) ⊗[k] (𝟙_ C ⟶ i.rep ⊗ B)

/-- Insert a pure pair `f ⊗ g` in the summand of `i`. -/
def cutBlock (i : SimpleClass C) (f : 𝟙_ C ⟶ A ⊗ (i.repᘁ : C))
    (g : 𝟙_ C ⟶ i.rep ⊗ B) : CutBlocks k A B :=
  DirectSum.lof k _ (fun j : SimpleClass C =>
    (𝟙_ C ⟶ A ⊗ (j.repᘁ : C)) ⊗[k] (𝟙_ C ⟶ j.rep ⊗ B)) i (f ⊗ₜ[k] g)

variable (A B) [HasLeftDual B] (ss : IsFiniteSemisimple (ᘁB : C))

/-- Sewing a separating cut gives `⨁ᵢ V(A,Sᵢᘁ) ⊗ V(Sᵢ,B) ≃ V(A,B)`.
Only the object `ᘁB` must be a finite sum of simples. -/
def sewingEquiv : CutBlocks k A B ≃ₗ[k] (𝟙_ C ⟶ A ⊗ B) :=
  (DirectSum.congrLinearEquiv (fun i : SimpleClass C =>
    (TensorProduct.comm k _ _) ≪≫ₗ
      TensorProduct.congr (bendLast k (ᘁB : C) B i.rep)
        (bendLast k i.rep (i.repᘁ : C) A))) ≪≫ₗ
    compositionEquiv k split ss A ≪≫ₗ (bendLast k (ᘁB : C) B A).symm

variable {A B}

@[simp] theorem sewingEquiv_cutBlock (i : SimpleClass C) (f : 𝟙_ C ⟶ A ⊗ (i.repᘁ : C))
    (g : 𝟙_ C ⟶ i.rep ⊗ B) :
    sewingEquiv k split A B ss (cutBlock k i f g) =
      g ≫ (bendLast k i.rep (i.repᘁ : C) A f) ▷ B := by
  simp only [sewingEquiv, cutBlock, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.congr_tmul]
  change (bendLast k (ᘁB : C) B A).symm (compositionEquiv k split ss A (channel k i
    (bendLast k (ᘁB : C) B i.rep g) (bendLast k i.rep (i.repᘁ : C) A f))) = _
  rw [compositionEquiv_channel, bendLast_symm_postcomp, LinearEquiv.symm_apply_apply]

/-- The seam contracts the adjacent factors by `ε_ S Sᘁ : Sᘁ ⊗ S ⟶ 𝟙`. -/
theorem sewingEquiv_contraction (i : SimpleClass C) (f : 𝟙_ C ⟶ A ⊗ (i.repᘁ : C))
    (g : 𝟙_ C ⟶ i.rep ⊗ B) :
    sewingEquiv k split A B ss (cutBlock k i f g) =
      g ≫ ((λ_ i.rep).inv ≫ f ▷ i.rep ≫ (α_ A (i.repᘁ : C) i.rep).hom ≫
        A ◁ ε_ i.rep (i.repᘁ : C) ≫ (ρ_ A).hom) ▷ B := by
  rw [sewingEquiv_cutBlock, bendLast_apply]

/-- An arbitrary resolution of `𝟙 (ᘁB)` computes the cut. In the summand
`a` the two morphisms before bending up are `ι a ≫ bendLast f` and `π a`. -/
theorem sewingEquiv_symm_apply {I : Type*} [Fintype I] {s : I → SimpleClass C}
    (π : ∀ a, (ᘁB : C) ⟶ (s a).rep) (ι : ∀ a, (s a).rep ⟶ (ᘁB : C))
    (total : ∑ a, π a ≫ ι a = 𝟙 (ᘁB : C)) (f : 𝟙_ C ⟶ A ⊗ B) :
    (sewingEquiv k split A B ss).symm f =
      ∑ a, cutBlock k (s a)
        ((bendLast k (s a).rep ((s a).repᘁ : C) A).symm
          (ι a ≫ bendLast k (ᘁB : C) B A f))
        ((bendLast k (ᘁB : C) B (s a).rep).symm (π a)) := by
  rw [LinearEquiv.symm_apply_eq, map_sum]
  simp only [sewingEquiv_cutBlock, LinearEquiv.apply_symm_apply, ← bendLast_symm_postcomp,
    ← map_sum, ← Category.assoc, ← Preadditive.sum_comp, total, Category.id_comp,
    LinearEquiv.symm_apply_apply]

/-- Transport the exterior legs by `a ⊗ 𝟙` and `𝟙 ⊗ b`, leaving the seam fixed. -/
def mapCutBlocks (a : A ⟶ A') (b : B ⟶ B') : CutBlocks k A B →ₗ[k] CutBlocks k A' B' :=
  DirectSum.lmap fun i : SimpleClass C =>
    TensorProduct.map (Linear.rightComp k (𝟙_ C) (a ▷ (i.repᘁ : C)))
      (Linear.rightComp k (𝟙_ C) (i.rep ◁ b))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [HasLeftDual B] in
@[simp] theorem mapCutBlocks_cutBlock (a : A ⟶ A') (b : B ⟶ B') (i : SimpleClass C)
    (f : 𝟙_ C ⟶ A ⊗ (i.repᘁ : C)) (g : 𝟙_ C ⟶ i.rep ⊗ B) :
    mapCutBlocks k a b (cutBlock k i f g) =
      cutBlock k i (f ≫ a ▷ (i.repᘁ : C)) (g ≫ i.rep ◁ b) := by
  simp [mapCutBlocks, cutBlock]

/-- Sewing commutes with arbitrary maps of the two exterior labels `A,B`. -/
theorem sewingEquiv_natural [HasLeftDual B'] (ss' : IsFiniteSemisimple (ᘁB' : C))
    (a : A ⟶ A') (b : B ⟶ B') (z : CutBlocks k A B) :
    sewingEquiv k split A' B' ss' (mapCutBlocks k a b z) =
      sewingEquiv k split A B ss z ≫ (a ⊗ₘ b) := by
  suffices h : (sewingEquiv k split A' B' ss').toLinearMap.comp (mapCutBlocks k a b) =
      (Linear.rightComp k (𝟙_ C) (a ⊗ₘ b)).comp (sewingEquiv k split A B ss).toLinearMap from
    DFunLike.congr_fun h z
  refine DirectSum.linearMap_ext _ fun i => TensorProduct.ext' fun f g => ?_
  change sewingEquiv k split A' B' ss' (mapCutBlocks k a b (cutBlock k i f g)) =
    sewingEquiv k split A B ss (cutBlock k i f g) ≫ (a ⊗ₘ b)
  rw [mapCutBlocks_cutBlock, sewingEquiv_cutBlock, sewingEquiv_cutBlock, bendLast_postcomp,
    comp_whiskerRight, Category.assoc, whisker_exchange_assoc, tensorHom_def', Category.assoc]

end CatLib.Semisimple
