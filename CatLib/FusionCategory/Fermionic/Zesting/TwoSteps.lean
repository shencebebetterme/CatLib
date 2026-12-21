/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:18:53 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Singleton

/-! # Two zestings as one scalar change over the base -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ}
namespace Marked
open Functor.LaxMonoidal
variable (M : Marked B)
local notation "H" => isFermion M.i
local notation "J" => M.inc
open Functor.Monoidal
local notation "S" => M.step.singleton
local notation "E" => liftEven (isFermion M.step.i) M.step.i (neutral M.step.i)
set_option maxHeartbeats 2400000

theorem pair_unit :
    M.pairData.ε.hom ≫ M.double.map (ε M.base) = ε (E) := by
  apply Piece.ext
  rfl

theorem pair_tensor (Y Z : B.C) :
    (M.pairData.μ (M.base.obj Y) (M.base.obj Z)).hom ≫ M.double.map (μ M.base Y Z) =
      μ (E) Y Z := by
  apply Piece.ext
  let I := liftEven (H) M.i (neutral M.i)
  change (((𝟙 ((J).obj (I.obj Y)) ⊗ₘ 𝟙 ((J).obj (I.obj Z))) ≫
      μ (J) (I.obj Y) (I.obj Z)) ≫ (J).map (𝟙 _)) ≫ (J).map (μ I Y Z) =
    μ (J) (I.obj Y) (I.obj Z) ≫ (J).map (μ I Y Z)
  rw [id_tensorHom_id,Category.id_comp,(J).map_id,Category.comp_id]

instance : M.two.Additive := inferInstanceAs (M.double ⋙ M.step.singleton).Additive
instance : M.two.Linear ℂ := inferInstanceAs ((M.double ⋙ M.step.singleton).Linear ℂ)

def twoShift : Shift M M.step.step (-1 * 1) (-Complex.I * 1) where
  F := M.two
  ff := (Plain.twiceFF _ M.lineIso (Functor.FullyFaithful.ofFullyFaithful M.inc)).comp
    M.step.singletonFF
  hits := M.hits
  parity _ := rfl
  data := M.twoData
  iso := Iso.refl _
  unit := by
    change ((ε (S) ≫ (S).map M.pairData.ε.hom) ≫ (S).map (M.double.map (ε M.base))) ≫ 𝟙 _ = _
    rw [Category.comp_id,Category.assoc,← (S).map_comp,M.pair_unit]
    rfl
  tensor Y Z := by
    change ((μ (S) (M.double.obj (M.base.obj Y)) (M.double.obj (M.base.obj Z)) ≫
      (S).map (M.pairData.μ (M.base.obj Y) (M.base.obj Z)).hom) ≫
      (S).map (M.double.map (μ M.base Y Z))) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ M.step.step.base Y Z
    rw [Category.comp_id,Category.assoc,← (S).map_comp,M.pair_tensor,id_tensorHom_id,Category.id_comp]
    rfl

theorem two_shift : Nonempty (Shift M M.step.step (-1) (-Complex.I)) := by
  simpa only [mul_one] using (⟨M.twoShift⟩ :
    Nonempty (Shift M M.step.step (-1 * 1) (-Complex.I * 1)))

end Marked
end CatLib.Fermionic.Zest