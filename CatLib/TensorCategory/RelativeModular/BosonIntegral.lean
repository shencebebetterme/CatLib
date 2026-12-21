/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:29:23 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Bosonization
public import CatLib.TensorCategory.RelativeModular.IntegralMono

/-! # Forgetting the central structure of an integral -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf.Bosonization
open CategoryTheory MonoidalCategory MonoidalOpposite Category
open Augmented RightModules Radford
open scoped MonObj ComonObj HopfObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {B : Center C} [HopfObj B]

abbrev Character (B : Center C) [HopfObj B] :=
  Mon.mk (mop B) ⟶ Mon.trivial (Center C)ᴹᵒᵖ

def forgetCharacter (χ : Character B) :
    Mon.mk (mop (carrier B)) ⟶ Mon.trivial Cᴹᵒᵖ :=
  Mon.Hom.mk' χ.hom.unmop.f.mop
    (Quiver.Hom.unmop_inj (congrArg Center.Hom.f
      (congrArg Quiver.Hom.unmop (IsMonHom.one_hom χ.hom))))
    (Quiver.Hom.unmop_inj (congrArg Center.Hom.f
      (congrArg Quiver.Hom.unmop (IsMonHom.mul_hom χ.hom))))

theorem forget_iff (χ : Character B) :
    forgetCharacter χ = (data B).augmentation ↔ χ = (leftData B).augmentation := by
  refine ⟨fun e => ?_,fun e => by rw [e]; rfl⟩
  apply Mon.Hom.ext
  apply Quiver.Hom.unmop_inj
  apply (Center.forget C).map_injective
  exact congrArg (fun g => g.hom.unmop) e

variable {I : Center C} (d : Integral (leftData B).augmentation (mop I))

theorem invariant : Invariant (data B).augmentation d.ι.unmop.f.mop :=
  Quiver.Hom.unmop_inj (congrArg Center.Hom.f (congrArg Quiver.Hom.unmop d.invariant))

section
variable (k : Type*) [Field k] {V : Type*} [Category* V] [FiniteMultitensorCategory k V]
    {A : Center V} [HopfObj A] {J : Center V}
    (a : Integral (leftData A).augmentation (mop J))

def underlying :
    Integral (data A).augmentation (mop J.1) := by
  let := CentralEnd.finiteMultitensor k V
  let := FiniteMultitensorCategory.reverseTensor k (Center V)
  let := FiniteMultitensorCategory.reverseTensor k V
  have hj := (isTensorInvertible_mop_iff J).mp ((leftData A).integral_invertible k a)
  have : Mono a.ι.unmop := (unmopEquiv (Center V)).functor.map_mono a.ι
  have : Mono a.ι.unmop.f := (Center.forget V).map_mono a.ι.unmop
  have : Mono a.ι.unmop.f.mop := (mopEquiv V).functor.map_mono a.ι.unmop.f
  exact (data A).ofMono k _ ((isTensorInvertible_mop_iff J.1).mpr (hj.map (Center.forget V)))
    (invariant a)

theorem underlying_character {χ : Character A} (h : a.Character χ) :
    (underlying k a).Character (forgetCharacter χ) :=
  Quiver.Hom.unmop_inj (congrArg Center.Hom.f (congrArg Quiver.Hom.unmop h))

end
end CatLib.CentralHopf.Bosonization
