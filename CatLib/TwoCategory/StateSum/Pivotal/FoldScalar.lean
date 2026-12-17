/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:08:49 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Cusp
public import CatLib.TwoCategory.StateSum.Pivotal.SimpleFolds
public import CatLib.TwoCategory.StateSum.Pivotal.Folds

/-! # Comparing the two fold scalars

For `f : A ⟶ X`, inserting `trL(𝟙 f)` at the source produces an endomorphism
of `f`. If it is scalar, tensoring by an object preserves that scalar. Apply
this to the two folds of a simple region and use its cusp.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y : B}
    {f : X ⟶ Y}
variable {P : Planar B} {A D : B}

section
variable {k : Type*} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)]

/-- The action of the left dimension on its own strand is multiplication by `a`. -/
def Planar.HasLoopScalar (P : Planar B) (f : X ⟶ Y) (a : k) : Prop :=
  sourceAction ((P.dual f).left (𝟙 f)) f = a • 𝟙 f

variable {a : k}

omit [Strict B] in
theorem Planar.HasLoopScalar.map {T : B ⥤ᵖ B} (h : P.HasLoopScalar f a)
    (s : Preserves P T) [(T.mapFunctor X Y).Additive] [(T.mapFunctor X Y).Linear k] :
    P.HasLoopScalar (T.map f) a := by
  unfold HasLoopScalar at *
  rw [(s f).left, ← T.map₂_id f, Ambi.map_left]
  change sourceAction (mapRegion T _) _ = a • T.map₂ (𝟙 f)
  rw [← map_sourceAction, h]
  exact map_smul ((T.mapFunctor X Y).mapLinearMap k) a (𝟙 f)

theorem Planar.HasLoopScalar.transport (h : P.HasLoopScalar f a) (p : A = X) (q : Y = D) :
    P.HasLoopScalar (eqToHom p ≫ f ≫ eqToHom q) a := by
  subst A D
  simpa using h

end

/-- Reversal of a transported arrow transports the reverse arrow in the opposite direction. -/
def starTransport (P : Planar B) (p : A = X) (q : Y = D) (f : X ⟶ Y) :
    (P.dual (eqToHom p ≫ f ≫ eqToHom q)).star ≅
      eqToHom q.symm ≫ (P.dual f).star ≫ eqToHom p.symm := by
  subst A D
  rw [eqToHom_refl, eqToHom_refl, Strict.id_comp, Strict.comp_id]
  exact eqToIso (by simp)

namespace Surface
variable (S : Surface G)

/-- The adjoint of either evaluation is the opposite coevaluation
(Douglas–Reutter C5, with both dual pairs written at `X`). -/
structure FoldAdjoints where
  positive (X : B) : (S.planar.dual (S.positive X).ev).star ≅ (S.negative X).coev
  negative (X : B) : (S.planar.dual (S.negative X).ev).star ≅ (S.positive X).coev

variable {S} (d : S.FoldAdjoints)

/-- Inserting the adjoint of the right contraction before the left
contraction exhibits the first cusp. -/
def FoldAdjoints.cusp (X : B) :
    (S.planar.dual (contractRight X (S.negative X).ev)).star ≫
      (G.R (S.positive X).ev X ≫ eqToHom (G.left_obj X)) ≅ 𝟙 X := by
  let T := leftTensor G X
  let q := (S.negative X).ev
  let i : (S.planar.dual (T.map q)).star ≅ T.map (S.positive X).coev :=
    (S.left X q).iso ≪≫ T.map₂Iso (d.negative X)
  let j := starTransport S.planar (G.assoc_obj X (S.dual X) X) (G.right_obj X) (T.map q)
  refine (j ▷ᵢ _) ≪≫ ?_
  refine ((eqToHom (G.right_obj X).symm ◁ᵢ
    (i ▷ᵢ eqToHom (G.assoc_obj X (S.dual X) X).symm)) ▷ᵢ _) ≪≫ ?_
  refine eqToIso ?_ ≪≫ (S.positive X).zigIso
  simp only [Category.assoc]
  rfl

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  (lin : TensorLinear k G)

include d lin in
/-- The two evaluations have the same nonzero loop scalar, although their
sources may be decomposable. -/
theorem FoldAdjoints.loopScalar (X : B) [SimpleObject X] :
    ∃ a : k, a ≠ 0 ∧ S.planar.HasLoopScalar (S.positive X).ev a ∧
      S.planar.HasLoopScalar (S.negative X).ev a := by
  let := LocallyFiniteSemisimple.finite (k := k) (B := B)
  let := S.simple_positive_ev k lin X (d.positive X)
  let := S.simple_negative_ev k lin X (d.negative X)
  have action {A : B} (f : A ⟶ G.unit) [Simple f] :
      ∃ a : k, S.planar.HasLoopScalar f a := by
    obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id k
      (sourceAction ((S.planar.dual f).left (𝟙 f)) f)
    exact ⟨a,ha.symm⟩
  obtain ⟨a,ha⟩ := action (S.positive X).ev
  obtain ⟨b,hb⟩ := action (S.negative X).ev
  let := lin.left_add
  let := lin.left_linear
  let := lin.right_add
  let := lin.right_linear
  have hp := (ha.map (S.right X)).transport rfl (G.left_obj X)
  have hq := (hb.map (S.left X)).transport (G.assoc_obj X (S.dual X) X) (G.right_obj X)
  rw [eqToHom_refl, Strict.id_comp] at hp
  obtain ⟨rfl,nz⟩ := S.compatible.cusp_of_iso (d.cusp X) hp hq
  exact ⟨_,nz,ha,hb⟩

end Surface
end CatLib.TwoCategory.StateSum
