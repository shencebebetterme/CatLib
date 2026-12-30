/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:05:57 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicTwist
public import CatLib.FusionCategory.ModularHeight.LocalMonodromy

/-! # Monodromy of the order-two line in the condensed cyclic model -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric
open CategoryTheory MonoidalCategory Limits TensorIdentityAut ModularHeight
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000

section
open PointedBraiding
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

theorem simpleScalar_eq_monodromy (j : SimpleClass C) (g h : (Skeleton C)ˣ)
    (he : h.val = toSkeleton j.rep) :
    ((monodromyHom C g).simpleScalar ℂ j : ℂ) =
      monodromy (hasScalarEnd_unit ℂ (C := C)) g h := by
  let s := monodromyHom C g
  let e : PointedBraiding.rep h ≅ j.rep :=
    (fromSkeleton C).mapIso (eqToIso he) ≪≫ fromSkeletonToSkeletonIso _
  have p := (character_scalar g (PointedBraiding.rep h) _).mpr
    (monodromy_spec (hasScalarEnd_unit ℂ (C := C)) g h)
  have t := s.naturality e.hom
  rw [s.simpleScalar_spec ℂ, show s.app (PointedBraiding.rep h) = _ from p,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp] at t
  exact smul_left_injective ℂ (fun h : e.hom = 0 => id_nonzero j.rep (by
    simpa [h] using e.inv_hom_id.symm)) t

theorem power_monodromy (g : (Skeleton C)ˣ) (i : ℕ) (s : HasScalarEnd ℂ (𝟙_ C)) :
    monodromy s (g ^ 2) (g ^ i) = (self s g ^ 4) ^ i := by
  let m : (Skeleton C)ˣ →* ℂˣ := MonoidHom.mk' (fun x => monodromy s x (g^2))
    (fun x y => monodromy_mul s x y _)
  rw [monodromy_comm, show monodromy s (g ^ i) (g ^ 2) = monodromy s g (g ^ 2) ^ i
      from map_pow m g i, monodromy_comm s g, pow_two g, monodromy_mul, monodromy_self,
    show self s g ^ 4 = self s g * self s g * (self s g * self s g) by
      rw [show 4 = 2 + 2 from rfl, pow_add, pow_two]]

end

variable (N : ℕ) [NeZero N]
local notation "Rg" => Mon.X (regular N)
local notation "D" => LocalModules Rg
attribute [local instance] braidedFusion commutative Abelian.hasFiniteBiproducts localFusion
  pointedFusion

theorem character (i : Fin 4) :
    letI := (localFusion N).rigid
    ((monodromyHom D (generator N ^ 2)).simpleScalar ℂ (numbering N i) : ℂ) =
      (-1 : ℂ) ^ i.val := by
  let := (localFusion N).rigid
  let := FusionCategory.simpleUnit (C := D) ℂ
  let := PointedBraiding.finiteUnits ℂ D
  have q : (PointedBraiding.self (hasScalarEnd_unit ℂ (C := D)) (generator N) : ℂ) =
      (Ising.ζ ^ 2)⁻¹ := by
    have e := local_form N 1
    rw [pow_one] at e
    exact (congrArg Units.val e).trans (twist_generator N)
  rw [simpleScalar_eq_monodromy _ _ _ (class_eq N i), power_monodromy,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, q, inv_pow, ← pow_mul,
    show 2 * 4 = 8 from rfl, Ising.ζ_pow_eight, inv_neg, inv_one]

end CatLib.CyclicMetric
