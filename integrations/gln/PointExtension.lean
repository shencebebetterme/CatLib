/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:48:16 +08:00
-/
import integrations.gln.ConnectedPoints
import CatLib.FusionCategory.Frobenius.AnalyticPoints

/-! # Restriction of scalars on complex points -/

noncomputable section
open Function Set NonPolarizableAndCovers
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.ComplexPoints
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

open scoped TensorProduct
variable (B D S : Type) [CommRing B] [CommRing D] [CommRing S]
    [Algebra B D] [Algebra B S] [Algebra B ℂ]

theorem eval (c : ℂ) (s : S) (x : Point B S) :
    Algebra.TensorProduct.liftEquivRight B ℂ S ℂ x.hom (c ⊗ₜ[B] s) = c * x.hom s := by
  rw [Algebra.TensorProduct.liftEquivRight_apply,Algebra.TensorProduct.lift_tmul]
  rfl

def extend : Point B S ≃ₜ Pts (ℂ ⊗[B] S) where
  toEquiv := Algebra.TensorProduct.liftEquivRight B ℂ S ℂ
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro a
    change Continuous (fun x : Point B S =>
      Algebra.TensorProduct.liftEquivRight B ℂ S ℂ x.hom a)
    induction a using TensorProduct.inductionOn with
    | tmul c s => simp_rw [eval]; exact continuous_const.mul (Point.continuous s)
    | add a b ha hb => simp_rw [map_add]; exact ha.add hb
  continuous_invFun := Point.continuous_iff.mpr fun a => Pts.continuous_eval (1 ⊗ₜ[B] a)

variable [Algebra D S] [IsScalarTower B D S]

theorem restrict :
    let _ := (Point.change B D S).toRingHom.toAlgebra
    let _ : IsScalarTower ℂ (ℂ ⊗[B] D) (ℂ ⊗[B] S) :=
      IsScalarTower.of_algebraMap_eq' (Point.change B D S).comp_algebraMap.symm
    (extend B D).symm ∘ Pts.res ∘ (extend B S) = Point.res B D S := by
  intro _ _
  funext x
  ext d
  change Algebra.TensorProduct.liftEquivRight B ℂ S ℂ x.hom
    (Point.change B D S (1 ⊗ₜ[B] d)) = x.hom (algebraMap D S d)
  rw [Point.change_tmul,eval,one_mul]

theorem covering [Algebra.Smooth ℂ (ℂ ⊗[B] D)] [Module.Finite D S] [Algebra.Etale D S]
    [IsDomain (ℂ ⊗[B] S)] :
    ConnectedSpace (Point B S) ∧ IsCoveringMap (Point.res B D S) := by
  let _ := (Point.change B D S).toRingHom.toAlgebra
  obtain ⟨tower,fin,et⟩ := Point.change_etale B D S
  have u := riemannExistence_holds.2.1 (ℂ ⊗[B] D) (ℂ ⊗[B] S) et fin
  have h := (u.1.comp_homeomorph (extend B S)).homeomorph_comp (extend B D).symm
  refine ⟨(extend B S).connectedSpace_iff.mpr (connected (ℂ ⊗[B] D) _),?_⟩
  rw [← show (extend B D).symm ∘ Pts.res ∘ (extend B S) = Point.res B D S from
    restrict B D S]
  exact h

open Lean in
run_cmd do
  for name in [``covering] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.ComplexPoints
