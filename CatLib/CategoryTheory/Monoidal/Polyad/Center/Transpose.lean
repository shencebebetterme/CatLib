/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:33:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Inverse

/-! # Transposing a homogeneous crossing across a dual -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
section
variable {L R W M : C}

def pull (f : L ⊗ A ⟶ A ⊗ R) (v : Z ⟶ A ⊗ W) (p : R ⊗ W ⟶ M) : L ⊗ Z ⟶ A ⊗ M :=
  L ◁ v ≫ (α_ _ _ _).inv ≫ f ▷ W ≫ (α_ _ _ _).hom ≫ A ◁ p

theorem pull_pre (f : L ⊗ A ⟶ A ⊗ R) (v : Z ⟶ A ⊗ W) (p : R ⊗ W ⟶ M) (i : X ⟶ Z) :
    pull f (i ≫ v) p = L ◁ i ≫ pull f v p := by rw [pull,pull,whiskerLeft_comp,assoc]

theorem pull_test (f : L ⊗ A ⟶ A ⊗ R) (d : L ⊗ B ⟶ B ⊗ R)
    (v : Z ⟶ A ⊗ W) (p : R ⊗ W ⟶ M) (i : A ⟶ B)
    (e : L ◁ i ≫ d = f ≫ i ▷ R) :
    pull d (v ≫ i ▷ W) p = pull f v p ≫ i ▷ M := by
  rw [pull,pull,whiskerLeft_comp,assoc,associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,e,comp_whiskerRight,assoc,associator_naturality_left_assoc,
    ← whisker_exchange]
  simp only [assoc]

theorem pull_post (f : L ⊗ A ⟶ A ⊗ R) (v : Z ⟶ A ⊗ W) (p : R ⊗ X ⟶ M) (i : W ⟶ X) :
    pull f (v ≫ A ◁ i) p = pull f v (R ◁ i ≫ p) := by
  rw [pull,pull,whiskerLeft_comp,assoc,associator_inv_naturality_right_assoc,
    whisker_exchange_assoc,associator_naturality_right_assoc,whiskerLeft_comp]

/-- Evaluating on the right dual test object converts the crossing
to the inverse change of variables. -/
theorem pull_cap [ExactPairing A B] (f : L ⊗ A ⟶ A ⊗ R) (d : R ⊗ B ⟶ B ⊗ L)
    (cap : seq d f ≫ ε_ A B ▷ R = R ◁ ε_ A B ≫ empty R)
    (v : Z ⟶ A ⊗ W) (p : R ⊗ W ⟶ M) :
    ((α_ R B Z).inv ≫ d ▷ Z ≫ (α_ B L Z).hom) ≫
        (tensorLeftHomEquiv _ A B _).symm (pull f v p) =
      R ◁ (tensorLeftHomEquiv _ A B _).symm v ≫ p := by
  dsimp only [tensorLeftHomEquiv,Equiv.coe_fn_symm_mk,pull]
  calc
    _ = 𝟙 _ ⊗≫ (d ▷ Z ≫ (B ⊗ L) ◁ v) ⊗≫ (B ◁ f) ▷ W ⊗≫
        ((B ⊗ A) ◁ p ≫ ε_ A B ▷ M) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (R ⊗ B) ◁ v ⊗≫ (seq d f ≫ ε_ A B ▷ R) ▷ W ⊗≫ p := by
      rw [← whisker_exchange d v,whisker_exchange (ε_ A B) p,seq]
      monoidal
    _ = _ := by rw [cap,empty]; monoidal

def evaluate (R M : C) [HasLeftDual R] : R ⊗ ((ᘁR) ⊗ M) ⟶ M :=
  (α_ _ _ _).inv ≫ ε_ (ᘁR) R ▷ M ≫ (λ_ M).hom

theorem pull_bijective [HasLeftDual R] [ExactPairing A B]
    (f : L ⊗ A ⟶ A ⊗ R) (d : R ⊗ B ⟶ B ⊗ L) [IsIso d]
    (cap : seq d f ≫ ε_ A B ▷ R = R ◁ ε_ A B ≫ empty R) (Z M : C) :
    Function.Bijective (fun v : Z ⟶ A ⊗ ((ᘁR) ⊗ M) => pull f v (evaluate R M)) := by
  let e : (B ⊗ L ⊗ Z ⟶ M) ≃ (R ⊗ B ⊗ Z ⟶ M) :=
    ((α_ R B Z).symm ≪≫ (asIso d ▷ᵢ Z) ≪≫ α_ B L Z).symm.homFromEquiv
  let t := (tensorLeftHomEquiv (L ⊗ Z) A B M).symm.trans e
  have u : ∀ v, t (pull f v (evaluate R M)) =
      (tensorLeftHomEquiv (B ⊗ Z) (ᘁR) R M).symm ((tensorLeftHomEquiv _ A B _).symm v) :=
    fun v => pull_cap f d cap v _
  exact (Function.Bijective.of_comp_iff' t.bijective _).mp (by
    simpa only [Function.comp_def,u] using
      (tensorLeftHomEquiv (B ⊗ Z) (ᘁR) R M).symm.bijective.comp
        (tensorLeftHomEquiv Z A B ((ᘁR) ⊗ M)).symm.bijective)

end

end CatLib.GradedCentralizer
