/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:13:41 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortWeights
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning

/-! # Bundling a graded intertwiner for the divided-power generators

Preserving integral degrees already controls both toral actions, so
only the two divided-power strings at each node need to be checked.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open CategoryTheory Module
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι} {X Y : WeightModule D}
  (f : X.obj.V ≃ₗ[k] Y.obj.V)
  (hp : ∀ a x, Y.p.proj a (f x) = f (X.p.proj a x))
  (hd : ∀ s i n x, f (X.obj.ρ (dp D s i n) x) = Y.obj.ρ (dp D s i n) (f x))

include hp in
private theorem toral (i : ι) (x : X.obj.V) :
    f (X.obj.ρ (specialize D (torus D i)) x) = Y.obj.ρ (specialize D (torus D i)) (f x) := by
  suffices e : f.toLinearMap ∘ₗ X.obj.ρ (specialize D (torus D i)) =
      Y.obj.ρ (specialize D (torus D i)) ∘ₗ f.toLinearMap from LinearMap.congr_fun e x
  apply X.p.basis.ext
  intro b
  have hx : X.p.proj (X.p.degree b) (X.p.basis b) = X.p.basis b := by simp
  have hy := (hp _ _).trans (congrArg f hx)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, X.hasWeight_of_proj hx,
    Y.hasWeight_of_proj hy, map_smul]

include hp in
private theorem toralInv (i : ι) (x : X.obj.V) :
    f (X.obj.ρ (specialize D (torusInv D i)) x) =
      Y.obj.ρ (specialize D (torusInv D i)) (f x) := by
  suffices e : f.toLinearMap ∘ₗ X.obj.ρ (specialize D (torusInv D i)) =
      Y.obj.ρ (specialize D (torusInv D i)) ∘ₗ f.toLinearMap from LinearMap.congr_fun e x
  apply X.p.basis.ext
  intro b
  have hx : X.p.proj (X.p.degree b) (X.p.basis b) = X.p.basis b := by simp
  have hy := (hp _ _).trans (congrArg f hx)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (X.hasWeight_of_proj hx).torusInv_apply, (Y.hasWeight_of_proj hy).torusInv_apply, map_smul]

include hp hd in
theorem intertwines (r : Specialized D) (x : X.obj.V) :
    f (X.obj.ρ r x) = Y.obj.ρ r (f x) := by
  induction r using generator_induction D with
  | one => rw [map_one, map_one, End.one_apply, End.one_apply]
  | smul c r hr => rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hr]
  | add r u hr hu => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hr, hu]
  | gen s i n r hr => rw [map_mul, map_mul, End.mul_apply, End.mul_apply, hd, hr]
  | tor i r hr => rw [map_mul, map_mul, End.mul_apply, End.mul_apply, toral f hp, hr]
  | inv i r hr => rw [map_mul, map_mul, End.mul_apply, End.mul_apply, toralInv f hp, hr]

def gradedIso : X ≅ Y :=
  isoMk (FiniteModuleRep.isoMk f.toModuleIso (intertwines f hp hd)) (fun a => by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (hp a))

end CatLib.QuantumGroup.Lusztig.WeightModule
