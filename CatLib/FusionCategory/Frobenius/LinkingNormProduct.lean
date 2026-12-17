/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:14:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTracePresentation
public import CatLib.FusionCategory.Frobenius.LocalTraceLink
public import CatLib.FusionCategory.Frobenius.LocalBlockRestrictedDiagonal
public import CatLib.FusionCategory.Dimension.BlockSignedMultiplicity

/-! # Squared norms under composition through a simple unit summand

The trace computation in Proposition 10.3 of Burciu–Palcoux, v3.
The three corners may belong to different module categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory FusionCenter BlockMorita
open scoped Classical MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V W X Y P Q Z : A} [Simple U] [Simple V] [Simple W]
    (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A)) (w : Retract W (𝟙_ A))

private theorem scalar_apply (z : End (𝟙_ A)) :
    unitComponentLinear ℂ u z.asHom = unitComponent ℂ u z := by
  let E := AlgEquiv.ofBijective (Algebra.ofId ℂ (End U)) (split_of_isAlgClosed A ℂ U)
  exact congrArg (fun f => E.symm (End.of f)) (Category.assoc u.i z.asHom u.r)

private theorem nested_cups (hx : column v X)
    [a : ExactPairing X Y] [b : ExactPairing Y X]
    [c : ExactPairing P Q] [d : ExactPairing Q P] :
    unitComponent ℂ u (End.of
      ((ExactPairing.tensor (X₁ := X) (Y₁ := Y) (X₂ := P) (Y₂ := Q)).coevaluation' ≫
       (ExactPairing.tensor (X₁ := Q) (Y₁ := P) (X₂ := Y) (Y₂ := X)).evaluation')) =
      unitComponent ℂ u (End.of (a.coevaluation' ≫ b.evaluation')) *
      unitComponent ℂ v (End.of (c.coevaluation' ≫ d.evaluation')) := by
  rw [← scalar_apply u, ← scalar_apply u]
  change unitComponentLinear ℂ u
    ((a.coevaluation' ⊗≫ (X ◁ c.coevaluation') ▷ Y ⊗≫ 𝟙 ((X ⊗ P) ⊗ (Q ⊗ Y))) ≫
    (𝟙 ((X ⊗ P) ⊗ (Q ⊗ Y)) ⊗≫ X ◁ (d.evaluation' ▷ Y) ⊗≫ b.evaluation')) = _
  have h := rightUnitAction_of_column ℂ v hx (c.coevaluation' ≫ d.evaluation')
  unfold rightUnitAction at h
  calc
    _ = unitComponentLinear ℂ u (a.coevaluation' ≫
        ((ρ_ X).inv ≫ X ◁ (c.coevaluation' ≫ d.evaluation') ≫
        (ρ_ X).hom) ▷ Y ≫ b.evaluation') := by congr 1; monoidal
    _ = _ := by
      rw [h, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
        Category.id_comp, Linear.comp_smul, map_smul, smul_eq_mul, mul_comm]

/-- Factorization for paired objects. Only the common middle support is used. -/
theorem pairing_product (hx : column v X) (hq : column v Q)
    [a : ExactPairing X Y] [b : ExactPairing Y X]
    [c : ExactPairing P Q] [d : ExactPairing Q P] :
    blockPairingNorm ℂ u w
      (ExactPairing.tensor (X₁ := X) (Y₁ := Y) (X₂ := P) (Y₂ := Q))
      (ExactPairing.tensor (X₁ := Q) (Y₁ := P) (X₂ := Y) (Y₂ := X)) =
      blockPairingNorm ℂ u v a b * blockPairingNorm ℂ v w c d := by
  unfold blockPairingNorm
  rw [nested_cups u v hx, nested_cups w v hq]
  ac_rfl

/-- Intrinsic squared norm in a rectangular block. -/
def squared (J : A) : ℂ :=
  blockNormOfIso ℂ u v (semisimple_iso_doubleDual ℂ
    (IsMultifusionCategory.semisimple (k := ℂ)) J).some

theorem squared_iso [Simple X] (e : X ≅ Y) : squared u v X = squared u v Y :=
  norm_iso u v e _ _

theorem squared_ne_zero [Simple X] (hx : block u v X) : squared u v X ≠ 0 :=
  blockPairingNorm_ne_zero ℂ u v _ _ hx

theorem squared_integral [Simple X] (hx : block u v X) : IsIntegral ℤ (squared u v X) := by
  let e := SimpleClass.repOfIso X
  rw [← squared_iso u v e]
  exact (blockNorm_totallyPositive ℂ u v (i := SimpleClass.of X)
    (block_of_retract u v (Retract.ofIso e) hx)).2

/-- In particular the norm of a simple value of a simple module functor
is the product of the norms of the argument and the functor. -/
theorem squared_product [Simple X] [Simple P] [Simple Z]
    (hx : block u v X) (hp : block v w P) (e : Z ≅ X ⊗ P) :
    squared u w Z = squared u v X * squared v w P := by
  let s := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) X).some
  let t := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) P).some
  let := FusionCenter.reversePairing s
  let := FusionCenter.reversePairing t
  let := Simple.of_iso e.symm
  rw [squared_iso u w e]
  exact (LocalTrace.pairing_norm u w _ _ _).symm.trans
    (pairing_product u v w hx.2 (LocalTrace.dual_column hp.1)
      (b := FusionCenter.reversePairing s) (d := FusionCenter.reversePairing t))

end CatLib.Frobenius.LocalBlock
