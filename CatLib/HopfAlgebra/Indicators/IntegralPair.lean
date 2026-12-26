/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:36:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.Symbol
public import CatLib.HopfAlgebra.Indicators.Power

/-! # Integral pairs in the central comonad of H-mod -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.Integrals
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid repFiniteTensor

attribute [local instance] centerRigid
open WithConv Coalgebra IntegralPairing
variable {I : FiniteModuleRep k H ⥤ Center (FiniteModuleRep k H)}
  (a : Center.forget _ ⊣ I) (D : FiniteModuleRep k H)

omit [FiniteDimensional k H] in
theorem line (h : IsTensorInvertible D) : Nonempty (D.V ≃ₗ[k] k) := by
  obtain ⟨Y,⟨e⟩,_⟩ := h
  let w : D.V ⊗[k] Y.V ≃ₗ[k] k := ((FiniteModuleRep.forget k H).mapIso e).toLinearEquiv
  have eq := w.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_self] at eq
  exact ⟨LinearEquiv.ofFinrankEq _ _ ((Nat.eq_one_of_dvd_one ⟨_,eq.symm⟩).trans (Module.finrank_self k).symm)⟩

variable (d : D.V ≃ₗ[k] k)

/-- The action of the adjoint algebra in these coordinates is multiplication. -/
theorem coord_action (b : (I.obj (𝟙_ _)).1.V) (z : (I.obj D).1.V) :
    coord k H a D d ((leftAction a D).hom.hom (b ⊗ₜ[k] z)) =
      coord k H a (𝟙_ _) (LinearEquiv.refl k k) b * coord k H a D d z := by
  let f : I.obj (𝟙_ _) ⊗ I.obj D ⟶ I.obj D :=
    (β_ (I.obj D) (I.obj (𝟙_ _))).inv ≫ ((inducedModules a).obj D).a
  unfold coord
  refine (symbol_nat k H _ _ _ f (b ⊗ₜ[k] z)).trans ?_
  apply symbol_tensor
  intro x y
  have e := congrArg (fun g => d (FiniteModuleRep.Hom.hom g |>.hom <| x ⊗ₜ[k] y)) (left_counit a D)
  exact e.trans (map_smul d (show k from (a.counit.app (𝟙_ _)).hom.hom x) ((a.counit.app D).hom.hom y))

variable (v : Normalization k a D)

def element : H := coord k H a D d (v.element.hom.hom (1 : k))

theorem invariant : element k H a D d v ∈ leftIntegrals (Bialgebra.counitAlgHom k H) := by
  intro b
  obtain ⟨x,rfl⟩ := (coord_bijective k H a (𝟙_ _) (LinearEquiv.refl k k)).surjective b
  unfold element
  rw [← coord_action]
  have e := v.invariant
  unfold LeftInvariant at e
  have t := congrArg (fun g => (FiniteModuleRep.Hom.hom g).hom (x ⊗ₜ[k] (1 : k))) e
  let c : k := (a.counit.app (𝟙_ _)).hom.hom x
  change (leftAction a D).hom.hom (x ⊗ₜ[k] v.element.hom.hom (1 : k)) =
    v.element.hom.hom (c • (1 : k)) at t
  rw [t, map_smul, map_smul]
  exact congrArg (fun r : k => r • element k H a D d v)
    (symbol_counit k H (I.obj (𝟙_ _)) (a.counit.app (𝟙_ _)).hom.hom x).symm

def functional : WithConv (H →ₗ[k] k) :=
  toConv (v.functional.f.hom.hom ∘ₗ
    (LinearEquiv.ofBijective _ (coord_bijective k H a D d)).symm.toLinearMap)

theorem functional_coord (z : (I.obj D).1.V) :
    (functional k H a D d v).ofConv (coord k H a D d z) = v.functional.f.hom.hom z :=
  congrArg v.functional.f.hom.hom
    ((LinearEquiv.ofBijective _ (coord_bijective k H a D d)).symm_apply_apply z)

theorem normalized : (functional k H a D d v).ofConv (element k H a D d v) = 1 :=
  (functional_coord k H a D d v _).trans
    (congrArg (fun g => (FiniteModuleRep.Hom.hom g).hom (1 : k)) v.normalized)

theorem coinvariant : functional k H a D d v ∈ leftIntegrals (dualCounit k H) := by
  intro f
  apply WithConv.ext
  apply LinearMap.ext
  intro h
  obtain ⟨z,rfl⟩ := (coord_bijective k H a D d).surjective h
  change (f * functional k H a D d v).ofConv (coord k H a D d z) =
    f.ofConv 1 * (functional k H a D d v).ofConv (coord k H a D d z)
  rw [functional_coord, LinearMap.convMul_apply]
  have e := (symbol_nat k H _ _ LinearMap.id v.functional z).symm.trans
    (symbol_unit k H (v.functional.f.hom.hom z))
  have m := congrArg f.ofConv e
  rw [map_smul, smul_eq_mul, mul_comm] at m
  refine Eq.trans ?_ m
  unfold coord
  rw [symbol_comul]
  change _ = f.ofConv (TensorProduct.rid k H
    (v.functional.f.hom.hom.lTensor H (QuantumDouble.coaction k H (I.obj D) z)))
  generalize QuantumDouble.coaction k H (I.obj D) z = t
  induction t with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    change f.ofConv x * (functional k H a D d v).ofConv (coord k H a D d y) =
      f.ofConv ((show k from v.functional.f.hom.hom y) • x)
    rw [functional_coord, map_smul, smul_eq_mul, mul_comm]

end CatLib.HopfIndicator
