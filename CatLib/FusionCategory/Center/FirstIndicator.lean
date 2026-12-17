/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionProjection
public import CatLib.FusionCategory.Center.Linear

/-! # Contraction of the first indicator -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped MonoidalCategory
namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false

section Rigidity

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closed diagonal can use any chosen right dual of its summand. -/
theorem centerDrinfeld_block_of_pairing (Z : Center C) {A T : C} (q : ExactPairing A T)
    (i : A ⟶ Z.1) (π : Z.1 ⟶ A) :
    (leftQuantumTrace (i ≫ centerDrinfeld Z ≫ (doubleDual C).map π)).asHom =
      q.coevaluation' ≫ i ▷ T ≫ (Z.2.β T).hom ≫ T ◁ π ≫ q.evaluation' := by
  let q₀ : ExactPairing A (Aᘁ : C) := inferInstance
  let e := rightDualIso q q₀
  have cup : q.coevaluation' ≫ A ◁ e.hom = η_ A (Aᘁ) := rightDualIso_coevaluation q q₀
  have cap : e.hom ▷ A ≫ ε_ A (Aᘁ) = q.evaluation' := rightDualIso_evaluation q q₀
  rw [centerDrinfeld_block, ← cup, Category.assoc, whisker_exchange_assoc, Z.2.naturality_assoc,
    ← whisker_exchange_assoc, cap]

omit [RightRigidCategory C] in
private theorem tensorCup {X Y X' Y' : C} (q₁ : ExactPairing X X') (q₂ : ExactPairing Y Y') :
    (@ExactPairing.tensor _ _ _ X Y X' Y' q₁ q₂).coevaluation' =
      q₁.coevaluation' ⊗≫ (X ◁ q₂.coevaluation') ▷ X' ⊗≫ 𝟙 ((X ⊗ Y) ⊗ (Y' ⊗ X')) := rfl

omit [RightRigidCategory C] in
private theorem tensorCap {X Y X' Y' : C} (q₁ : ExactPairing X X') (q₂ : ExactPairing Y Y') :
    (@ExactPairing.tensor _ _ _ X Y X' Y' q₁ q₂).evaluation' =
      𝟙 ((Y' ⊗ X') ⊗ (X ⊗ Y)) ⊗≫ Y' ◁ (q₁.evaluation' ▷ Y) ⊗≫ q₂.evaluation' := rfl

/-- Closing the A-cup on a conjugate summand contracts the dual pair that occurs
at the right of the argument of the universal natural family. -/
private theorem shortenDiagonal (A V : C) (F : tensorLeft ((A ⊗ V) ⊗ (Aᘁ : C)) ⟶ tensorRight V) :
    let B := (Aᘁ : C)
    let D := (Bᘁ : C)
    let W := (Vᘁ : C)
    let U := (A ⊗ V) ⊗ B
    let T := D ⊗ (W ⊗ B)
    let q : ExactPairing U T := @ExactPairing.tensor _ _ _ (A ⊗ V) B (W ⊗ B) D
      (@ExactPairing.tensor _ _ _ A V B W inferInstance inferInstance) inferInstance
    let val (S : C) : U ⊗ S ⟶ S ⊗ V := F.app S
    let a := (α_ U T A).hom ≫ F.app (T ⊗ A) ≫ (α_ T A V).hom
    q.coevaluation' ≫ (tensorRightHomEquiv (U ⊗ T) A B (T ⊗ (A ⊗ V))) a ≫
      (α_ T (A ⊗ V) B).hom ≫ q.evaluation' =
      η_ A B ⊗≫ (A ◁ η_ V W) ▷ B ⊗≫ ((A ⊗ V) ◁ η_ B D) ▷ (W ⊗ B) ⊗≫
      (val (D ⊗ W)) ▷ B ⊗≫ (D ◁ ε_ V W) ▷ B ⊗≫ ε_ B D := by
  intro B D W U T q val a
  let k : T ⊗ A ⟶ D ⊗ W := 𝟙 (T ⊗ A) ⊗≫ (D ⊗ W) ◁ ε_ A B ⊗≫ 𝟙 (D ⊗ W)
  have hn : val (T ⊗ A) ≫ k ▷ V = U ◁ k ≫ val (D ⊗ W) := (F.naturality k).symm
  let cup := η_ A B ⊗≫ (A ◁ η_ V W) ▷ B ⊗≫ 𝟙 ((A ⊗ V) ⊗ (W ⊗ B))
  let cap := 𝟙 ((W ⊗ B) ⊗ (A ⊗ V)) ⊗≫ W ◁ (ε_ A B ▷ V) ⊗≫ ε_ V W
  calc
    _ = (cup ⊗≫ ((A ⊗ V) ◁ η_ B D) ▷ (W ⊗ B) ⊗≫ 𝟙 (U ⊗ T)) ≫
        (tensorRightHomEquiv (U ⊗ T) A B (T ⊗ (A ⊗ V))) a ≫ (α_ T (A ⊗ V) B).hom ≫
        (𝟙 (T ⊗ U) ⊗≫ D ◁ (cap ▷ B) ⊗≫ ε_ B D) := by
      rw [tensorCup, tensorCup, tensorCap, tensorCap]
      dsimp only [cup, cap, U, T, B, D, W, ExactPairing.coevaluation, ExactPairing.evaluation]
      monoidal
    _ = cup ⊗≫ ((A ⊗ V) ◁ η_ B D) ▷ (W ⊗ B) ⊗≫ (U ⊗ T) ◁ η_ A B ⊗≫
        (val (T ⊗ A) ≫ k ▷ V) ▷ B ⊗≫ (D ◁ ε_ V W) ▷ B ⊗≫ ε_ B D := by
      dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk, a, cap, k, val, U, T, B, W, D]
      monoidal
    _ = cup ⊗≫ ((A ⊗ V) ◁ η_ B D) ▷ (W ⊗ B) ⊗≫
        (U ⊗ (D ⊗ W)) ◁ ((B ◁ η_ A B) ⊗≫ (ε_ A B ▷ B)) ⊗≫
        (val (D ⊗ W)) ▷ B ⊗≫ (D ◁ ε_ V W) ▷ B ⊗≫ ε_ B D := by
      rw [hn]
      dsimp only [k, U, T]
      monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; dsimp only [cup]; monoidal

/-- Closure of the family component left by the snake cancellation. -/
def reducedClosure (A V : C) :
    let B := (Aᘁ : C)
    let D := (Bᘁ : C)
    let W := (Vᘁ : C)
    let S := D ⊗ W
    (((A ⊗ V) ⊗ B) ⊗ S ⟶ S ⊗ V) → (𝟙_ C ⟶ 𝟙_ C) :=
  fun f => η_ A (Aᘁ) ⊗≫ (A ◁ η_ V (Vᘁ)) ▷ (Aᘁ : C) ⊗≫
    ((A ⊗ V) ◁ η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ▷ ((Vᘁ : C) ⊗ (Aᘁ : C)) ⊗≫
    f ▷ (Aᘁ : C) ⊗≫ (((Aᘁ : C)ᘁ : C) ◁ ε_ V (Vᘁ)) ▷ (Aᘁ : C) ⊗≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)

section Additive

variable [Preadditive C] [MonoidalPreadditive C]

private theorem reducedClosure_match (A V : C) (hz : ∀ f : 𝟙_ C ⟶ V, f = 0) :
    let B := (Aᘁ : C)
    let D := (Bᘁ : C)
    let W := (Vᘁ : C)
    let U := (A ⊗ V) ⊗ B
    let S := D ⊗ W
    ∀ (b : S ⟶ A) (a : A ⟶ S), reducedClosure A V
      (U ◁ b ≫ (α_ (A ⊗ V) B A).hom ≫ (A ⊗ V) ◁ ε_ A B ≫ (ρ_ _).hom ≫ a ▷ V) = 0 := by
  intro B D W U S b a
  let z : 𝟙_ C ⟶ V := η_ V W ⊗≫ (V ◁ η_ B D) ▷ W ⊗≫ (V ⊗ B) ◁ b ⊗≫ V ◁ ε_ A B ⊗≫ 𝟙 V
  calc
    _ = η_ A B ⊗≫ (A ◁ z) ▷ B ⊗≫ a ▷ V ▷ B ⊗≫ (D ◁ ε_ V W) ▷ B ⊗≫ ε_ B D := by
      dsimp only [reducedClosure, z, B, D, W, S, U]
      monoidal
    _ = _ := by rw [hz z]; simp [monoidalComp]

end Additive
end Rigidity

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

private theorem reducedClosure_component (V : C) (i j : SimpleClass C)
    (hz : ∀ f : 𝟙_ C ⟶ V, f = 0) :
    let S := ((i.repᘁ : C)ᘁ : C) ⊗ (Vᘁ : C)
    let W := fun b : SimpleClass C => (b.rep ⊗ V) ⊗ b.repᘁ
    let F := inductionEndEquiv k (W i) V (biproduct.ι W i)
    ∀ (b : S ⟶ j.rep) (a : j.rep ⟶ S),
      reducedClosure i.rep V ((W i) ◁ b ≫ F.app j.rep ≫ a ▷ V) = 0 := by
  intro S W F b a
  by_cases hij : i = j
  · subst j
    dsimp only [F]
    rw [endFamily_component_self]
    simpa only [Category.assoc] using reducedClosure_match i.rep V hz b a
  · dsimp only [F]
    rw [endFamily_component_ne k V hij]
    simp [reducedClosure, monoidalComp]

/-- A diagonal of the induction end is the reduced closure of its natural family. -/
theorem induction_diagonal_eq_reducedClosure (V : C) (i : SimpleClass C) :
    let W := fun b : SimpleClass C => (b.rep ⊗ V) ⊗ b.repᘁ
    let T := ((W i)ᘁ : C)
    η_ (W i) T ≫ biproduct.ι W i ▷ T ≫ (endCrossingIso k T V).hom ≫
      T ◁ biproduct.π W i ≫ ε_ (W i) T = reducedClosure i.rep V
        ((inductionEndEquiv k (W i) V (biproduct.ι W i)).app (((i.repᘁ : C)ᘁ : C) ⊗ (Vᘁ : C))) := by
  intro W T
  let A := i.rep
  let B := (Aᘁ : C)
  let D := (Bᘁ : C)
  let H := (Vᘁ : C)
  let S := D ⊗ H
  let U := W i
  let T' := D ⊗ (H ⊗ B)
  let q : ExactPairing U T' := @ExactPairing.tensor _ _ _ (A ⊗ V) B (H ⊗ B) D
    (@ExactPairing.tensor _ _ _ A V B H inferInstance inferInstance) inferInstance
  let F := inductionEndEquiv k U V (biproduct.ι W i)
  let Z := centralInductionObj k V
  have h := (centerDrinfeld_block Z (biproduct.ι W i) (biproduct.π W i)).symm.trans
    (centerDrinfeld_block_of_pairing Z q (biproduct.ι W i) (biproduct.π W i))
  refine h.trans ?_
  change q.coevaluation' ≫ biproduct.ι W i ▷ T' ≫ (endCrossingIso k T' V).hom ≫
    T' ◁ biproduct.π W i ≫ q.evaluation' = _
  rw [← Category.assoc _ _ q.evaluation', ← Category.assoc _ _ q.evaluation',
    endCrossing_projection k V T' (biproduct.ι W i) i, Category.assoc]
  exact shortenDiagonal A V F

/-- For an inducing object receiving no maps from the unit, every simple
summand has zero diagonal in the closed crossing of the induction end. -/
theorem induction_diagonal_zero (V : C) (hz : ∀ f : 𝟙_ C ⟶ V, f = 0) (i : SimpleClass C) :
    let W := fun b : SimpleClass C => (b.rep ⊗ V) ⊗ b.repᘁ
    let T := ((W i)ᘁ : C)
    η_ (W i) T ≫ biproduct.ι W i ▷ T ≫ (endCrossingIso k T V).hom ≫
      T ◁ biproduct.π W i ≫ ε_ (W i) T = 0 := by
  intro W T
  let A := i.rep
  let S := ((Aᘁ : C)ᘁ : C) ⊗ (Vᘁ : C)
  let U := W i
  let F := inductionEndEquiv k U V (biproduct.ι W i)
  refine (induction_diagonal_eq_reducedClosure k V i).trans ?_
  change reducedClosure A V (F.app S) = 0
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k S
  dsimp only [F]
  rw [endFamily_sum k (biproduct.ι W i) e]
  have expand (g : Fin n → (U ⊗ S ⟶ S ⊗ V)) :
      reducedClosure A V (∑ j, g j) = ∑ j, reducedClosure A V (g j) := by
    simp only [reducedClosure, monoidalComp, sum_whiskerRight, Preadditive.comp_sum,
      Preadditive.sum_comp]
  rw [expand]
  exact Finset.sum_eq_zero fun j _ => reducedClosure_component k V i (v j) hz _ _

/-- The first inverse twist trace vanishes on every induced object whose
underlying input has no unit summand, in any rank. -/
theorem induction_inverseTrace_zero_of_hom_zero [RigidCategory (Center C)]
    (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (V : C) (hz : ∀ f : 𝟙_ C ⟶ V, f = 0) :
    r.trace (r.θ.inv.app (centralInductionObj k V)) = 0 := by
  let W := fun i : SimpleClass C => (i.rep ⊗ V) ⊗ i.repᘁ
  let Z := centralInductionObj k V
  have h : leftQuantumTrace (centerDrinfeld Z) = 0 := by
    rw [induction_drinfeld_trace_sum k V]
    apply Finset.sum_eq_zero
    intro i _
    exact End.ext ((centerDrinfeld_block Z (biproduct.ι W i) (biproduct.π W i)).trans
      (induction_diagonal_zero k V hz i))
  exact End.ext (Center.ext _ _ ((forget_inverseTwist_trace p r ht Z).trans (congrArg End.asHom h)))

end CatLib.FusionCenter
