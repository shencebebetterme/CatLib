/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The induced object `⨁ᵢ X'ᵢ ⊗ V ⊗ Xᵢ` is a conjugation coend.
-/
public import CatLib.TensorCategory.Center.Averaging.ConjCoend
public import CatLib.TensorCategory.Center.Averaging.Induction

@[expose] public section
/-! # The induced object is a conjugation coend -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Bend

variable (V : C) {A W : C}

/-- The morphism `(Z' ⊗ V ⊗ Z) ⊗ A ⟶ W` obtained from `ν Z : (V ⊗ Z) ⊗ A ⟶ Z ⊗ W` by an
evaluation of `Z` with its right dual `Z'`. -/
def bendComp (ν : ∀ Z, (V ⊗ Z) ⊗ A ⟶ Z ⊗ W) (Z Z' : C) [ExactPairing Z Z'] :
    (Z' ⊗ V ⊗ Z) ⊗ A ⟶ W :=
  (α_ Z' (V ⊗ Z) A).hom ≫ (tensorLeftHomEquiv ((V ⊗ Z) ⊗ A) Z Z' W).symm (ν Z)

/-- The morphisms `bendComp` of a natural family are dinatural in `Z`. -/
theorem bendComp_dinatural (ν : ∀ Z, (V ⊗ Z) ⊗ A ⟶ Z ⊗ W)
    (hν : ∀ {Z Z' : C} (f : Z ⟶ Z'), (V ◁ f) ▷ A ≫ ν Z' = ν Z ≫ f ▷ W)
    (Z Z' Y Y' : C) [ExactPairing Z Z'] [ExactPairing Y Y'] (f : Z ⟶ Y) :
    dmap V (rightMate Z Z' Y Y' f) (𝟙 Z) ▷ A ≫ bendComp V ν Z Z' =
      dmap V (𝟙 Y') f ▷ A ≫ bendComp V ν Y Y' := by
  dsimp only [dmap, bendComp, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, id_whiskerRight,
    Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ (rightMate Z Z' Y Y' f ▷ ((V ⊗ Z) ⊗ A) ≫ Z' ◁ ν Z) ⊗≫ ε_ Z Z' ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Y' ◁ ν Z ≫ rightMate Z Z' Y Y' f ▷ (Z ⊗ W)) ⊗≫ ε_ Z Z' ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ Y' ◁ ν Z ⊗≫ (rightMate Z Z' Y Y' f ▷ Z ≫ ε_ Z Z') ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ Y' ◁ (ν Z ≫ f ▷ W) ⊗≫ ε_ Y Y' ▷ W ⊗≫ 𝟙 _ := by
      rw [rightMate_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ Y' ◁ ((V ◁ f) ▷ A ≫ ν Y) ⊗≫ ε_ Y Y' ▷ W ⊗≫ 𝟙 _ := by
      rw [hν]
    _ = _ := by
      monoidal

end Bend

section Coend

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)

/-- The canonical morphism `V ⊗ Z ⟶ Z ⊗ ⨁ᵢ X' i ⊗ V ⊗ X i`, for an object `Z` with a right dual
`Z'`: a coevaluation of `Z` followed by the canonical morphism `iota`. -/
noncomputable def conjIota (Z Z' : C) [ExactPairing Z Z'] : V ⊗ Z ⟶ Z ⊗ indObj X X' V :=
  (λ_ (V ⊗ Z)).inv ≫ η_ Z Z' ▷ (V ⊗ Z) ≫ (α_ Z Z' (V ⊗ Z)).hom ≫ Z ◁ iota X' V h Z Z'

omit [Fintype ι] in
/-- The morphisms `conjIota` are natural in `Z`. -/
theorem conjIota_natural (Z Z' Y Y' : C) [ExactPairing Z Z'] [ExactPairing Y Y'] (f : Z ⟶ Y) :
    V ◁ f ≫ conjIota X' V h Y Y' = conjIota X' V h Z Z' ≫ f ▷ indObj X X' V := by
  have key := iota_dinatural X' V h Z Z' Y Y' f
  dsimp only [dmap] at key
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, id_whiskerRight,
    Category.id_comp] at key
  dsimp only [conjIota]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (V ◁ f) ≫ η_ Y Y' ▷ (V ⊗ Y)) ⊗≫ Y ◁ iota X' V h Y Y' := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y Y' ▷ (V ⊗ Z) ≫ (Y ⊗ Y') ◁ (V ◁ f)) ⊗≫ Y ◁ iota X' V h Y Y' := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ η_ Y Y' ▷ (V ⊗ Z) ⊗≫ Y ◁ (Y' ◁ V ◁ f ≫ iota X' V h Y Y') := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y Y' ≫ Y ◁ rightMate Z Z' Y Y' f) ▷ (V ⊗ Z) ⊗≫ Y ◁ iota X' V h Z Z' := by
      rw [← key]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Z Z' ▷ (V ⊗ Z) ⊗≫ (f ▷ (Z' ⊗ V ⊗ Z) ≫ Y ◁ iota X' V h Z Z') := by
      rw [coevaluation_rightMate]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Z Z' ▷ (V ⊗ Z) ⊗≫ (Z ◁ iota X' V h Z Z' ≫ f ▷ indObj X X' V) := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

omit [Fintype ι] in
/-- The morphism `conjIota` does not depend on the right dual. -/
theorem conjIota_eq (Z Z' Z'' : C) [ExactPairing Z Z'] [ExactPairing Z Z''] :
    conjIota X' V h Z Z' = conjIota X' V h Z Z'' := by
  have key := conjIota_natural X' V h Z Z'' Z Z' (𝟙 Z)
  rwa [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.comp_id] at key

omit [Fintype ι] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A composite with `conjIota` is the transpose of the composite with `iota`. -/
theorem conjIota_whiskerRight_comp (Z Z' : C) [ExactPairing Z Z'] {A W : C}
    (g : indObj X X' V ⊗ A ⟶ W) :
    conjIota X' V h Z Z' ▷ A ≫ (α_ Z (indObj X X' V) A).hom ≫ Z ◁ g =
      tensorLeftHomEquiv ((V ⊗ Z) ⊗ A) Z Z' W
        ((α_ Z' (V ⊗ Z) A).inv ≫ iota X' V h Z Z' ▷ A ≫ g) := by
  dsimp only [conjIota, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- Morphisms out of `(⨁ᵢ X' i ⊗ V ⊗ X i) ⊗ A` are determined by their composites with the
morphisms `conjIota` of the members of the family. -/
theorem conjIota_hom_ext {A W : C} {g g' : indObj X X' V ⊗ A ⟶ W}
    (hg : ∀ i, conjIota X' V h (X i) (X' i) ▷ A ≫ (α_ (X i) (indObj X X' V) A).hom ≫ X i ◁ g =
      conjIota X' V h (X i) (X' i) ▷ A ≫ (α_ (X i) (indObj X X' V) A).hom ≫ X i ◁ g') :
    g = g' := by
  apply indObj_whiskerRight_hom_ext X' V h
  intro i
  have key := hg i
  rw [conjIota_whiskerRight_comp, conjIota_whiskerRight_comp] at key
  exact (cancel_epi _).mp ((tensorLeftHomEquiv _ _ _ _).injective key)

/-- **Universal property.** A family `ν Z : (V ⊗ Z) ⊗ A ⟶ Z ⊗ W` natural in `Z` factors
through the morphisms `conjIota` by the morphism assembled from its members on the family. -/
theorem conjIota_desc {A W : C} (ν : ∀ Z, (V ⊗ Z) ⊗ A ⟶ Z ⊗ W)
    (hν : ∀ {Z Z' : C} (f : Z ⟶ Z'), (V ◁ f) ▷ A ≫ ν Z' = ν Z ≫ f ▷ W)
    (Z Z' : C) [ExactPairing Z Z'] :
    conjIota X' V h Z Z' ▷ A ≫ (α_ Z (indObj X X' V) A).hom ≫
      Z ◁ ∑ i, prj X X' V i ▷ A ≫ bendComp V ν (X i) (X' i) = ν Z := by
  have key : iota X' V h Z Z' ▷ A ≫ ∑ i, prj X X' V i ▷ A ≫ bendComp V ν (X i) (X' i) =
      bendComp V ν Z Z' :=
    map_iota_desc X' V (tensorRight A) h (fun Z Z' _ => bendComp V ν Z Z')
      (fun Z Z' Y Y' _ _ f => bendComp_dinatural V ν hν Z Z' Y Y' f) Z Z'
  rw [conjIota_whiskerRight_comp, key, bendComp, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

section RightRigid

variable [RightRigidCategory C]

/-- The object `⨁ᵢ X' i ⊗ V ⊗ X i` as a conjugation coend of `V`. -/
noncomputable def conjCoend : ConjCoend V where
  T := indObj X X' V
  u Z := conjIota X' V h Z Zᘁ
  u_natural f := conjIota_natural X' V h _ _ _ _ f
  hom_ext g g' hg := conjIota_hom_ext X' V h fun i => by
    have key := hg (X i)
    rwa [conjIota_eq X' V h (X i) (X i)ᘁ (X' i)] at key
  exists_desc ν hν :=
    ⟨∑ i, prj X X' V i ▷ _ ≫ bendComp V ν (X i) (X' i), fun Z => conjIota_desc X' V h ν hν Z Zᘁ⟩

end RightRigid

end Coend

end CenterInduction
