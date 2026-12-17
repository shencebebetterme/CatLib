/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:22:37 +08:00
-/
module

public import CatLib.Modular.WZW.RootSwap
public import CatLib.HopfAlgebra.Quantum.RootFactorIntegral
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning

/-! # Intertwiners for a single simple root

The root factor corrected by the Cartan swap intertwines the entire
divided-power string at its node and all torus generators. In rank one
these generate the full specialization, giving a natural isomorphism of
graded modules. Higher rank requires the other positive-root factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ) (i : Fin t.rank) (X Y : t.WeightModules k)
local notation "D" => t.quantumDatum k
local notation "V" => X.obj.V ⊗[ℂ] Y.obj.V

/-- The finite root operator intertwines every divided power at its own node. -/
theorem simpleRootFactor_dp (s : Half) (n : ℕ) (z : V) :
    X.simpleRootFactor Y i
        ((FiniteModuleRep.tensor X.obj Y.obj).ρ (dp (D) s i n) z) =
      X.obj.tensorAction Y.obj (RootFactor.twisted (D) s i n) (X.simpleRootFactor Y i z) := by
  have e := congrArg (X.obj.tensorAction Y.obj)
    (RootFactor.partialSum_dp (D) i _ (t.rootCoefficient_zero k i le_rfl) s n)
  change X.obj.tensorAction Y.obj (t.rootFactor k i * _) =
    X.obj.tensorAction Y.obj (_ * t.rootFactor k i) at e
  rw [map_mul, map_mul, t.rootFactor_action] at e
  exact LinearMap.congr_fun e z

theorem rootSwap_dp (s : Half) (n : ℕ) (z : V) :
    t.rootSwap k i X Y ((FiniteModuleRep.tensor X.obj Y.obj).ρ (dp (D) s i n) z) =
    (FiniteModuleRep.tensor Y.obj X.obj).ρ (dp (D) s i n) (t.rootSwap k i X Y z) := by
  rw [rootSwap, LinearEquiv.trans_apply, LinearEquiv.trans_apply, simpleRootFactor_dp,
    cartanSwap_twisted]

/-- In rank one the torus and these divided powers generate the whole algebra. -/
theorem rootSwap_comm (hi : ∀ j, j = i) (r : t.restricted k) (z : V) :
    t.rootSwap k i X Y ((FiniteModuleRep.tensor X.obj Y.obj).ρ r z) =
    (FiniteModuleRep.tensor Y.obj X.obj).ρ r (t.rootSwap k i X Y z) := by
  induction r using generator_induction (D) with
  | one => rw [map_one, map_one, Module.End.one_apply, Module.End.one_apply]
  | smul c r hr => rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hr]
  | add r u hr hu => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hr, hu]
  | gen s j n r hr =>
    rw [hi j, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, rootSwap_dp, hr]
  | tor j r hr =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, rootSwap_torus, hr]
  | inv j r hr =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, rootSwap_torusInv, hr]

/-- The single-node crossing bundled as an isomorphism of graded representations. -/
def rootCrossing (hi : ∀ j, j = i) : X ⊗ Y ≅ Y ⊗ X :=
  WeightModule.isoMk (FiniteModuleRep.isoMk (t.rootSwap k i X Y).toModuleIso
    (t.rootSwap_comm k i X Y hi)) (fun a => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact t.rootSwap_proj k i X Y a z)

theorem rootCrossing_natural (hi : ∀ j, j = i) {X' Y' : t.WeightModules k}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (t.rootCrossing k i X' Y' hi).hom =
      (t.rootCrossing k i X Y hi).hom ≫ (g ⊗ₘ f) := by
  apply WeightModule.hom_ext
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (t.rootSwap_natural k i X Y f g z).symm

/-- The crossing on the entire type A₁ integral weight category. -/
abbrev crossingA1 (k : ℕ) (X Y : (DynkinType.A 1).WeightModules k) : X ⊗ Y ≅ Y ⊗ X :=
  (DynkinType.A 1).rootCrossing k 0 X Y (fun _ => Subsingleton.elim _ _)

end CatLib.WZW.DynkinType
