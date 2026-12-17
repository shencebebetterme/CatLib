/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:09:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualCenterComparison
public import CatLib.TensorCategory.Module.DualCenterTensor
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence
public import CatLib.TensorCategory.Module.RegularDoubleDual
public import CatLib.FusionCategory.DoubleDual
public import CatLib.FusionCategory.MoritaWitness

/-! # Morita invariance of the Drinfeld center

For a Morita witness with `B^rev ≃ D = Fun_C(M,M)`, the central action
identifies `Z(C)` with the reverse braiding on `Z(D)`. The regular
`B`-module gives the same description of `Z(B)`. Thus the two center
equivalences each reverse the braiding, and their comparison preserves it.
See EGNO, *Tensor Categories*, Theorem 8.12.3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k]
namespace DualModuleCategory
variable (C M : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear k]
  [∀ m : M, (actionRight C m).Additive] [∀ m : M, (actionRight C m).Linear k]
local notation "D" => DualModuleCategory C M k
local instance (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

/-- When double duality holds, `Z(C) ≃ᵇʳ Z(C*_M)^rev` via central translations. -/
def centerEquivalence [(doubleDualAction k C M).IsEquivalence] :
    letI := reverseBraiding (Center D)
    LinearBraidedEquivalence k (Center C) (Center D) := by
  let J := centerAction C M k
  let : J.IsEquivalence := centerActionIsEquivalenceOfDoubleDual k C M
  let b := centerActionBraided k C M
  letI := reverseBraiding (Center D)
  exact {
    equiv := J.asEquivalence
    braided := b
    additive := inferInstanceAs ((centerAction C M k).Additive)
    linear := inferInstanceAs ((centerAction C M k).Linear k) }

end DualModuleCategory

namespace MoritaDualEquivalence
variable {k} {C B M : Type*} [Category* C] [FusionCategory k C] [Category* B] [FusionCategory k B]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
  (e : MoritaDualEquivalence (C := C) (D := B) k M)
local notation "D" => DualModuleCategory C M k
local notation "R" => DualModuleCategory B B k

/-- An exact Morita witness induces an actual linear braided equivalence
`Z(C) ≃ᵇʳ Z(B)` of the Drinfeld centers, over any ground field. -/
def braidedCenterEquivalence (ex : IsExactModuleAction C M) : LinearBraidedEquivalence k (Center C) (Center B) := by
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let ss := ex.semisimple k
  let s := Classical.choice (e.nonempty_simples ss)
  let : (DualModuleCategory.doubleDualAction k C M).IsEquivalence :=
    DualModuleCategory.doubleDualIsEquivalence k ss s.rep (Simple.not_isZero s.rep)
  let (X : B) : (actionLeft B X).Additive := inferInstanceAs (tensorLeft X).Additive
  let (X : B) : (actionLeft B X).Linear k := inferInstanceAs ((tensorLeft X).Linear k)
  let (X : B) : (actionRight B X).Additive := inferInstanceAs (tensorRight X).Additive
  let (X : B) : (actionRight B X).Linear k := inferInstanceAs ((tensorRight X).Linear k)
  let : (DualModuleCategory.doubleDualAction k B B).IsEquivalence := DualModuleCategory.regularDoubleDualIsEquivalence k B
  let a := DualModuleCategory.centerEquivalence k C M
  let b := DualModuleCategory.centerEquivalence k B B
  let r := regularMoritaDualEquivalence k B
  let p := (FusionCenter.linearMapEquivalence (k := k) e.equiv.functor).symm.trans
    (FusionCenter.linearMapEquivalence (k := k) r.equiv.functor)
  let q := p.reverse
  letI := reverseBraiding (Center D)
  letI := reverseBraiding (Center R)
  exact (a.trans q).trans b.symm

end MoritaDualEquivalence

universe w v u
variable {k} {C : Type u} [Category.{v} C] [FusionCategory k C] {B : Type*} [Category* B] [FusionCategory k B]

/-- Categorical Morita equivalence of fusion categories implies linear
braided equivalence of their Drinfeld centers. -/
theorem AreCategoricallyMoritaEquivalent.equivalentCenters (h : AreCategoricallyMoritaEquivalent.{w,v} k C B) :
    HaveEquivalentCenters k C B := by
  obtain ⟨M, _, _, _, _, _, ex, ⟨e⟩⟩ := h
  let E := e.braidedCenterEquivalence ex
  refine ⟨E.equiv, ⟨E.braided⟩, ?_⟩
  intro X Y r f g t h
  have hh : t = r • f + g := Center.ext _ _ h
  rw [hh, E.equiv.functor.map_add, E.equiv.functor.map_smul]
  rfl

end CatLib
