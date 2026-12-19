/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:38:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DualRepresentable
public import CatLib.CategoryTheory.Monoidal.Duality.PerfectEvaluation
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # The scalar pairing of a rigid linear category -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteVectorDual
open CategoryTheory Limits MonoidalCategory Opposite
open scoped Classical CategoryTheory.Prod
set_option maxHeartbeats 650000
universe v
variable (k : Type v) [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
set_option backward.isDefEq.respectTransparency false

/-- Place an object in the second argument of (b,X) ↦ Hom(b ⊗ X,𝟙)*. -/
def scalar (C : Type*) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] :
    C ⥤ C ⥤ ModuleCat.{v} k :=
  (curriedTensor C).flip ⋙ (Functor.whiskeringRight C C (ModuleCat.{v} k)).obj (probe k (𝟙_ C))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] in
theorem scalar_map {X Y : C} (f : X ⟶ Y) (b : C) (φ : Module.Dual k (b ⊗ X ⟶ 𝟙_ C))
    (g : b ⊗ Y ⟶ 𝟙_ C) :
    (show Module.Dual k (b ⊗ Y ⟶ 𝟙_ C) from (((scalar k C).map f).app b).hom φ) g =
      φ (b ◁ f ≫ g) := rfl

omit [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] in
theorem transpose_bijective (X Y Z : C) [ExactPairing Y Z] :
    Function.Bijective (fun f : X ⟶ Y => Z ◁ f ≫ ε_ Y Z) := by
  let i := (ρ_ Y).symm.homToEquiv.trans (tensorLeftHomEquiv X Y Z (𝟙_ C)).symm
  convert i.bijective using 1
  funext f
  dsimp [i,tensorLeftHomEquiv]
  monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Evaluation on a single tensor detects a transformation into the pairing. -/
theorem scalar_ext (V : C ⥤ ModuleCat.{v} k) (Y : C) {α β : V ⟶ (scalar k C).obj Y}
    (h : ∀ x : V.obj (Yᘁ),
      (show Module.Dual k (Yᘁ ⊗ Y ⟶ 𝟙_ C) from (α.app (Yᘁ)).hom x) (ε_ Y (Yᘁ)) =
      (show Module.Dual k (Yᘁ ⊗ Y ⟶ 𝟙_ C) from (β.app (Yᘁ)).hom x) (ε_ Y (Yᘁ))) :
    α = β := by
  ext b x
  apply LinearMap.ext
  intro g
  obtain ⟨f,rfl⟩ := (perfectEvaluation (HasRightDual.exact (X := Y)) b).surjective g
  let d : ((scalar k C).obj Y).obj (Yᘁ) → k :=
    fun u => (show Module.Dual k (Yᘁ ⊗ Y ⟶ 𝟙_ C) from u) (ε_ Y (Yᘁ))
  exact (congrArg (fun t => d (ModuleCat.Hom.hom t x)) (α.naturality f).symm).trans
    ((h ((V.map f).hom x)).trans (congrArg (fun t => d (ModuleCat.Hom.hom t x)) (β.naturality f)))

section
variable [LocallyFinite k C]
omit [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Recover maps in C from their scalar tests by biduality. -/
theorem scalar_bijective (X Y : C) :
    Function.Bijective ((scalar k C).map (X := X) (Y := Y)) := by
  let V := (scalar k C).obj X
  let E := Module.evalEquiv k (Yᘁ ⊗ X ⟶ 𝟙_ C)
  let D (α : V ⟶ (scalar k C).obj Y) : Module.Dual k (Module.Dual k (Yᘁ ⊗ X ⟶ 𝟙_ C)) :=
    (Module.Dual.eval k (Yᘁ ⊗ Y ⟶ 𝟙_ C) (ε_ Y (Yᘁ))).comp (α.app (Yᘁ)).hom
  have eq (f : X ⟶ Y) : D ((scalar k C).map f) = E (Yᘁ ◁ f ≫ ε_ Y (Yᘁ)) := rfl
  constructor
  · intro f g h
    apply (transpose_bijective X Y (Yᘁ)).injective
    apply E.injective
    rw [← eq,← eq,h]
  · intro α
    obtain ⟨f,hf⟩ := (transpose_bijective X Y (Yᘁ)).surjective (E.symm (D α))
    have h : D ((scalar k C).map f) = D α := by dsimp only at hf; rw [eq,hf,E.apply_symm_apply]
    exact ⟨f,scalar_ext k V Y (fun x => LinearMap.congr_fun h x)⟩

instance scalar_full : (scalar k C).Full where
  map_surjective := (scalar_bijective k _ _).surjective

instance scalar_faithful : (scalar k C).Faithful where
  map_injective h := (scalar_bijective k _ _).injective h

end

end CatLib.FiniteVectorDual
