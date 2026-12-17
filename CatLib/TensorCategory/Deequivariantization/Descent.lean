/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:36:09 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.DescentMaps
public import CatLib.CategoryTheory.RetractImage

/-! # Galois descent for algebra objects

Twisting by `ρ(g⁻¹)` gives an action on right modules over `A`.
The Galois isomorphism identifies `Ind(X ⊗ A)` with the equivariant
free module on `X ⊗ A`. Separability and Maschke's splitting imply that
every equivariant module is a retract of such a free module. Together
with descent of morphisms, this proves `C ≃ (C_A)ᴳ`.

The descent argument does not require a braiding on `C`.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory Limits MonObj EquivariantObject CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts preservesBiproduct_of_preservesProduct

section Free
variable {C G : Type*} [Category* C] [Group G] [Finite G] [Abelian C]

/-- The permutation of a constant biproduct by `g ↦ g⁻¹`. -/
def inversionIso (G : Type*) [Group G] [Finite G] (X : C) :
    (⨁ fun _ : G => X) ≅ (⨁ fun _ : G => X) where
  hom := biproduct.lift fun g => biproduct.π (fun _ : G => X) g⁻¹
  inv := biproduct.lift fun g => biproduct.π (fun _ : G => X) g⁻¹
  hom_inv_id := by
    apply biproduct.hom_ext
    intro g
    rw [Category.assoc, biproduct.lift_π, biproduct.lift_π, inv_inv, Category.id_comp]
  inv_hom_id := by
    apply biproduct.hom_ext
    intro g
    rw [Category.assoc, biproduct.lift_π, biproduct.lift_π, inv_inv, Category.id_comp]

variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  (A : Mon C) (ρ : G →* End A) [IsIso (canonicalMap A ρ)]

local notation "T" => rightModuleMonad A.X
local notation "D" => RightModules A.X

/-- Tensor the Galois isomorphism by `X` and put the component indexed by
`g⁻¹` in summand `g`, as dictated by the convention for twisting modules. -/
def freeGaloisIso (X : C) : (X ⊗ A.X) ⊗ A.X ≅ ⨁ fun _ : G => X ⊗ A.X := by
  letI := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
  exact (α_ X A.X A.X) ≪≫ (tensorLeft X).mapIso (asIso (canonicalMap A ρ)) ≪≫
    (tensorLeft X).mapBiproduct (fun _ : G => A.X) ≪≫ inversionIso G (X ⊗ A.X)

theorem freeGaloisIso_π (X : C) (g : G) :
    (freeGaloisIso A ρ X).hom ≫ biproduct.π _ g =
      (X ⊗ A.X) ◁ actHom A ρ g⁻¹ ≫ (α_ X A.X A.X).hom ≫ X ◁ μ[A.X] := by
  dsimp only [freeGaloisIso, Iso.trans_hom, inversionIso, Functor.mapIso_hom, asIso_hom]
  rw [Category.assoc, Category.assoc, Category.assoc, biproduct.lift_π, Functor.mapBiproduct_hom]
  erw [biproduct.lift_π, ← Functor.map_comp, canonicalMap_π]
  change (α_ X A.X A.X).hom ≫ X ◁ (A.X ◁ actHom A ρ g⁻¹ ≫ μ[A.X]) = _
  rw [whiskerLeft_comp, associator_naturality_right_assoc]

/-- The comparison on `X ⊗ A` maps to induction of the ordinary free module
on `X`, using multiplication as its identity component. -/
def freeToInduction (X : C) :
    letI := action A ρ
    (comparison A ρ).obj (X ⊗ A.X) ⟶ (induction G (D)).obj ((T).free.obj X) := by
  letI := action A ρ
  let M := (T).free.obj X
  exact inductionLift (Y := (comparison A ρ).obj (X ⊗ A.X)) (X := M) ⟨M.a, M.assoc.symm⟩

/-- After forgetting both structures, the comparison on a free module
is exactly the Galois isomorphism above. -/
theorem freeToInduction_underlying (X : C) :
    letI := action A ρ
    (freeToInduction A ρ X).hom.f ≫
        ((T).forget.mapBiproduct (orbit G ((T).free.obj X))).hom =
      (freeGaloisIso A ρ X).hom := by
  let := action A ρ
  apply biproduct.hom_ext
  intro g
  erw [freeGaloisIso_π A ρ X g, Category.assoc, Functor.mapBiproduct_hom, biproduct.lift_π]
  change (T).forget.map (freeToInduction A ρ X).hom ≫ (T).forget.map _ = _
  rw [← Functor.map_comp]
  dsimp only [freeToInduction, inductionLift]
  rw [biproduct.lift_π]
  rfl

/-- The induced object of every free right module belongs to the comparison image. -/
def freeInductionIso (X : C) :
    letI := action A ρ
    (comparison A ρ).obj (X ⊗ A.X) ≅ (induction G (D)).obj ((T).free.obj X) := by
  letI := action A ρ
  let p := freeToInduction A ρ X
  letI : IsIso ((forget G (D) ⋙ (T).forget).map p) := by
    change IsIso (freeToInduction A ρ X).hom.f
    apply (isIso_comp_right_iff _ ((T).forget.mapBiproduct (orbit G ((T).free.obj X))).hom).mp
    rw [freeToInduction_underlying]
    infer_instance
  letI := isIso_of_reflects_iso p (forget G (D) ⋙ (T).forget)
  exact asIso p

end Free

variable (k : Type*) [Field k] {C G : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Group G] (A : Mon C) (ρ : G →* End A)

/-- Twisting scalars does not change the underlying maps, hence preserves linear combinations. -/
theorem action_linear (g : G) :
    letI := action A ρ
    (act (RightModules A.X) g).Linear k := by
  let := action A ρ
  exact { map_smul := by intros; apply Monad.Algebra.Hom.ext; rfl }

variable [RigidCategory C] [Fintype G] [NeZero (Fintype.card G : k)]
  [IsIso (canonicalMap A ρ)] [IsSplitMono η[A.X]]

include k in
/-- Every equivariant module is a summand of an equivariant free module.
The two splittings come from Maschke averaging and separability, respectively. -/
theorem comparison_dense (sep : IsSeparableAlgebraObject A.X) (Y : EquivariantModules A ρ) :
    (comparison A ρ).essImage Y := by
  let := action A ρ
  let (g : G) : (act (RightModules A.X) g).Linear k := action_linear k A ρ g
  obtain ⟨r⟩ := RightModules.nonempty_freeRetract sep Y.obj
  exact mem_essImage_of_retract (fullyFaithful A ρ)
    ((inductionRetract k Y).trans ((r.map (induction G (RightModules A.X))).trans
      (Retract.ofIso (freeInductionIso A ρ Y.obj.A).symm)))

/-- Galois descent `C ≃ (C_A)ᴳ` for a split, separable Galois algebra
in a linear rigid abelian monoidal category with `|G|` invertible. -/
def descent (sep : IsSeparableAlgebraObject A.X) : C ≌ EquivariantModules A ρ := by
  letI := (fullyFaithful A ρ).full
  letI := (fullyFaithful A ρ).faithful
  letI : (comparison A ρ).EssSurj := ⟨comparison_dense k A ρ sep⟩
  letI : (comparison A ρ).IsEquivalence := {}
  exact (comparison A ρ).asEquivalence

@[simp] theorem descent_functor (sep : IsSeparableAlgebraObject A.X) :
    (descent k A ρ sep).functor = comparison A ρ := rfl

end CatLib.GaloisAlgebra
