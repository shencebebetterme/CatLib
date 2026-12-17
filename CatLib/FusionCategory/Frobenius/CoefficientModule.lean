/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:21:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarScalars
public import CatLib.FusionCategory.Frobenius.FiniteHomology

/-! # The finite Hochschild module of the braid algebra

The scalars on homology are induced by multiplying the coefficient slot
of invariant chains. Finiteness holds for every homological degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

section
variable (A : Type*) [CommRing A] {U W : ModuleCat.{0} ℂ} (e : U ≅ W) [Module A W]

@[instance_reducible] def viaIso : Module A U :=
  letI : SMul A U := ⟨fun r x => e.inv (r • e.hom x)⟩
  Function.Injective.module A e.hom.hom.toAddMonoidHom e.toLinearEquiv.injective
    (fun r x => e.toLinearEquiv.apply_symm_apply (r • e.hom x))

theorem smul_viaIso (r : A) (t : U ⟶ U) (u : W ⟶ W) (z : U)
    (act : ∀ x : W, r • x = u x) (h : t ≫ e.hom = e.hom ≫ u) :
    letI := viaIso A e
    r • z = t z := by
  change e.inv (r • e.hom z) = t z
  rw [act, ← ModuleCat.comp_apply e.hom u, ← h, ← ModuleCat.comp_apply,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem finite_viaIso [Module.Finite A W] :
    letI := viaIso A e
    Module.Finite A U := by
  let := viaIso A e
  let g : W →ₗ[A] U := {
    toFun := e.inv
    map_add' := map_add e.inv.hom
    map_smul' := by
      intro r y
      change e.inv (r • y) = e.inv (r • e.hom (e.inv y))
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] }
  exact Module.Finite.of_surjective g e.toLinearEquiv.symm.surjective

end

section
variable {D : Type*} [Category.{0} D] [MonoidalCategory D] (Y : D) [MonObj Y]
    [BraidedCategory D] [IsCommMonObj Y] [Abelian D] [MonoidalPreadditive D] [Linear ℂ D]
    (q : Rotation ℂ D)
    [PreservesFiniteColimits (tensorLeft Y)] [PreservesFiniteColimits (tensorRight Y)]
attribute [local instance] bimodAbelian Rotation.trace_additive
local notation "M" => Bimod.regular (Mon.mk Y)
local notation "L" => Rotation.traceFunctor Y q

theorem transfer_finite [HasProjectiveResolutions (Bimod (Mon.mk Y) (Mon.mk Y))]
    (proj : ∀ n, Projective (Bar.middle Y n)) (n : ℕ) (A : Type*) [CommRing A]
    (a : A → (𝟙_ D ⟶ Y)) [Module A (((L).leftDerived n).obj M)]
    [Module.Finite A (((L).leftDerived n).obj M)]
    (act : ∀ (r : A) (w : ((L).leftDerived n).obj M),
      r • w = ((L).leftDerived n).map (Invariant.leftEnd Y M (a r)) w) :
    ∃ m : Module A ((Bar.invariantComplex Y q M).homology n),
      letI := m
      Module.Finite A ((Bar.invariantComplex Y q M).homology n) ∧
      ∀ (r : A) (z : (Bar.invariantComplex Y q M).homology n),
        r • z = HomologicalComplex.homologyMap (Bar.coefficient Y q M (a r)) n z := by
  let e := Bar.derivedIso Y q proj n
  exact ⟨viaIso A e, finite_viaIso A e, fun r z =>
    smul_viaIso A e r _ _ z (act r) (Bar.coefficient_natural Y q proj (a r) n)⟩

end

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
  (X : C) (p : PivotalStructure C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "Reg" => Bimod.regular (Mon.mk (total X))
local notation "K" => indComplex p (total X)
local notation "T" => Rotation.traceFunctor (total X) (indRotation p)

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
  bimodAbelian Rotation.trace_additive ind_resolutions leftDerived_additive

theorem exists_homologyModule (n : ℕ) :
    ∃ m : Module R ((K).homology n),
      letI := m
      Module.Finite R ((K).homology n) ∧
      ∀ (r : R) (z : (K).homology n),
        r • z = HomologicalComplex.homologyMap
          (Bar.coefficient B (indRotation p) Reg (scalarPoint X r)) n z := by
  let := imageModule X ((T).leftDerived n) Reg
  have : Module.Finite R (((T).leftDerived n).obj Reg) := derivedTrace_finite X p n
  exact transfer_finite B (indRotation p) (fun i => ind_projective ℂ (Bar.middle B i))
    n R (scalarPoint X) (fun _ _ => rfl)

@[instance_reducible] def homologyModule (n : ℕ) : Module R ((K).homology n) :=
  (exists_homologyModule X p n).choose

/-- The action is induced by multiplication on the coefficient slot. -/
theorem homology_smul (n : ℕ) (r : R) (z : (K).homology n) :
    letI := homologyModule X p n
    r • z = HomologicalComplex.homologyMap
      (Bar.coefficient B (indRotation p) Reg (scalarPoint X r)) n z :=
  (exists_homologyModule X p n).choose_spec.2 r z

/-- The finiteness assertion within Proposition 3.1, in all degrees. -/
theorem homology_finite (n : ℕ) :
    letI := homologyModule X p n
    Module.Finite R ((K).homology n) :=
  (exists_homologyModule X p n).choose_spec.1

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
