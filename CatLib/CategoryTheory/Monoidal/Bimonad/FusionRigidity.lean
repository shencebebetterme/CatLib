/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:22:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Closed
public import CatLib.CategoryTheory.Monoidal.Bimonad.LeftAntipode
public import CatLib.CategoryTheory.Monoidal.Bimonad.RightAntipode

/-! # Fusion and unary antipodes -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

theorem left_dual_of_operator (M : T.Algebra) [HasRightDual M.A]
    [IsIso (leftOperator (𝟙_ C) M)] [IsIso (leftOperator (M.Aᘁ) M)] :
    Nonempty (HasRightDual M) := by
  let X := M.A
  let D := M.Aᘁ
  have i : IsIso (leftOperator D M).f := T.forget.map_isIso (leftOperator (M.Aᘁ) M)
  let u := inv (leftOperator D M).f ≫ T.map (ε_ X D) ≫ η T.toFunctor
  let b := tensorRightHomEquiv _ X D _ u ≫ (λ_ D).hom
  have e : b ▷ X ≫ ε_ X D = u := by
    apply (tensorRightHomEquiv _ X D _).injective
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
    simp [b,D,X]
  have ev : T.map (ε_ X D) ≫ η T.toFunctor =
      δ T.toFunctor D X ≫ (b ⊗ₘ M.a) ≫ ε_ X D := by
    rw [tensorHom_def',Category.assoc,e,← Category.assoc]
    exact (IsIso.hom_inv_id_assoc (leftOperator D M).f _).symm
  apply (Compatible.right_iff M).mpr
  suffices h : Compatible T.toFunctor M.a b from ⟨b,h,fun _ k => k.right_unique h⟩
  refine ⟨ev,?_⟩
  have j : IsIso (leftOperator (𝟙_ C) M).f := T.forget.map_isIso (leftOperator (𝟙_ C) M)
  apply (tensorRightHomEquiv _ X D X).symm.injective
  apply (cancel_epi (leftOperator (𝟙_ C) M).f).mp
  let v := (α_ X D X).hom ≫ X ◁ ε_ X D ≫ (ρ_ X).hom
  change (δ T.toFunctor (𝟙_ C) X ≫ T.obj (𝟙_ C) ◁ M.a) ≫
      (T.map (η_ X D) ≫ δ T.toFunctor X D ≫ (M.a ⊗ₘ b)) ▷ X ≫ v =
    (δ T.toFunctor (𝟙_ C) X ≫ T.obj (𝟙_ C) ◁ M.a) ≫
      (η T.toFunctor ≫ η_ X D) ▷ X ≫ v
  dsimp only [v]
  rw [Category.assoc,whisker_exchange_assoc,Category.assoc,
    comp_whiskerRight,comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,
    Category.assoc,← tensorHom_def_assoc,
    δ_natural_left_assoc,associator_naturality_assoc,associativity_assoc,
    tensorHom_comp_whiskerLeft_assoc,whiskerLeft_comp_tensorHom_assoc,← ev,
    tensorHom_def',whiskerLeft_comp,Category.assoc,Category.assoc,
    δ_natural_right_assoc,rightUnitor_naturality,right_unitality_hom_assoc,
    ← Functor.map_comp_assoc,← Functor.map_comp_assoc,← Functor.map_comp_assoc,
    Category.assoc,Category.assoc,ExactPairing.evaluation_coevaluation_assoc,
    whisker_exchange_assoc,leftUnitor_naturality_assoc,
    left_unitality_hom_assoc]
  simp [X]

theorem right_dual_of_operator (M : T.Algebra) [HasLeftDual M.A]
    [IsIso (rightOperator M (𝟙_ C))] [IsIso (rightOperator M (ᘁM.A))] :
    Nonempty (HasLeftDual M) := by
  let X := M.A
  let D := ᘁM.A
  have i : IsIso (rightOperator M D).f := T.forget.map_isIso (rightOperator M (ᘁM.A))
  let u := inv (rightOperator M D).f ≫ T.map (ε_ D X) ≫ η T.toFunctor
  let b := tensorLeftHomEquiv _ D X _ u ≫ (ρ_ D).hom
  have e : X ◁ b ≫ ε_ D X = u := by
    apply (tensorLeftHomEquiv _ D X _).injective
    rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation]
    simp [b,D,X]
  have ev : T.map (ε_ D X) ≫ η T.toFunctor =
      δ T.toFunctor X D ≫ (M.a ⊗ₘ b) ≫ ε_ D X := by
    rw [tensorHom_def,Category.assoc,e,← Category.assoc]
    exact (IsIso.hom_inv_id_assoc (rightOperator M D).f _).symm
  apply (Compatible.left_iff M).mpr
  suffices h : Compatible T.toFunctor b M.a from ⟨b,h,fun _ k => k.left_unique h⟩
  refine ⟨ev,?_⟩
  have j : IsIso (rightOperator M (𝟙_ C)).f := T.forget.map_isIso (rightOperator M (𝟙_ C))
  apply (tensorLeftHomEquiv _ D X X).symm.injective
  apply (cancel_epi (rightOperator M (𝟙_ C)).f).mp
  let v := (α_ X D X).inv ≫ ε_ D X ▷ X ≫ (λ_ X).hom
  change (δ T.toFunctor X (𝟙_ C) ≫ M.a ▷ T.obj (𝟙_ C)) ≫
      X ◁ (T.map (η_ D X) ≫ δ T.toFunctor D X ≫ (b ⊗ₘ M.a)) ≫ v =
    (δ T.toFunctor X (𝟙_ C) ≫ M.a ▷ T.obj (𝟙_ C)) ≫
      X ◁ (η T.toFunctor ≫ η_ D X) ≫ v
  dsimp only [v]
  rw [Category.assoc,← whisker_exchange_assoc,Category.assoc,
    whiskerLeft_comp,whiskerLeft_comp,whiskerLeft_comp,Category.assoc,Category.assoc,
    Category.assoc,← tensorHom_def'_assoc,
    δ_natural_right_assoc,associator_inv_naturality_assoc,associativity_inv_assoc,
    tensorHom_comp_whiskerRight_assoc,whiskerRight_comp_tensorHom_assoc,← ev,
    tensorHom_def,comp_whiskerRight,Category.assoc,Category.assoc,
    δ_natural_left_assoc,leftUnitor_naturality,left_unitality_hom_assoc,
    ← Functor.map_comp_assoc,← Functor.map_comp_assoc,← Functor.map_comp_assoc,
    Category.assoc,Category.assoc,ExactPairing.coevaluation_evaluation_assoc,
    ← whisker_exchange_assoc,rightUnitor_naturality_assoc,
    right_unitality_hom_assoc]
  simp [X]

theorem left_unary_iff [RightRigidCategory C] (T : Monad C) [IsBimonad T] :
    Nonempty (LeftAntipode T) ↔ LeftFusionInvertible T := by
  constructor
  · rintro ⟨s⟩
    obtain ⟨r⟩ := s.rigid
    exact (leftFusion_iff T).mpr fun X M => leftOperator_iso X M
  · intro h
    apply (LeftAntipode.iff_free T).mpr
    intro X
    have hi := (leftFusion_iff T).mp h
    exact left_dual_of_operator (T.free.obj X)

theorem right_unary_iff [LeftRigidCategory C] (T : Monad C) [IsBimonad T] :
    Nonempty (RightAntipode T) ↔ RightFusionInvertible T := by
  constructor
  · rintro ⟨s⟩
    obtain ⟨r⟩ := s.rigid
    exact (rightFusion_iff T).mpr fun M X => rightOperator_iso M X
  · intro h
    apply (RightAntipode.iff_free T).mpr
    intro X
    have hi := (rightFusion_iff T).mp h
    exact right_dual_of_operator (T.free.obj X)

end CatLib.Bimonad
