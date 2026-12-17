/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:52:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraComponents
public import CatLib.FusionCategory.ReverseTensor
public import CatLib.CategoryTheory.Monoidal.Duality.Pairings
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual
public import CatLib.TensorCategory.QuantumTraceLaws

/-! # Trace coordinates in the two factors of the enveloping category

Represent a map to a double dual by an endomorphism and a pair of duality
pairings. Tensor functors transport these coordinates. Reflection from the
dual object to the reversed tensor category transposes the endomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false


open FusionCenter MonoidalOpposite
attribute [local instance 2000] RightRigidCategory.rightDual
variable (k : Type*) [Field k] {C E : Type*} [Category* C] [Category* E]
  [FusionCategory k C] [FusionCategory k E] {X : C}
variable (F : C ⥤ E) [F.Monoidal] (p : Pairings X)

/-- A tensor functor transports both pairings. -/
def mapPairings : Pairings (F.obj X) where
  dual := F.obj p.dual
  forward := letI := p.forward; mapExactPairing F _ _
  backward := letI := p.backward; mapExactPairing F _ _

/-- Push a double-dual morphism forward, inserting the canonical change of duals. -/
def mapLift (a : X ⟶ (doubleDual C).obj X) : F.obj X ⟶ (doubleDual E).obj (F.obj X) :=
  F.map (a ≫ p.liftIso.inv) ≫ (mapPairings k F p).liftIso.hom

/-- Closing the chosen two-sided pairing computes the trace of its lift. -/
theorem pairings_trace : quantumDimension k p.liftIso.hom = pairingTrace k p.forward p.backward := by
  symm
  apply (pairingTrace_eq_iff k p.forward p.backward _).mpr
  rw [← quantumDimension_asHom]
  have h := (leftQuantumTrace_of_pairings p.forward p.backward (𝟙 X)).symm
  simp only [id_whiskerRight, Category.id_comp] at h
  exact h

/-- The map to double duals transported by a strong linear tensor functor has
the original trace on every simple source. -/
theorem mapLift_trace [IsAlgClosed k] [Simple X] [F.Additive] [F.Linear k]
    (a : X ⟶ (doubleDual C).obj X) : quantumDimension k (mapLift k F p a) = quantumDimension k a := by
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k (a ≫ p.liftIso.inv)
  have ha : c • p.liftIso.hom = a := by simpa [Linear.smul_comp] using hc =≫ p.liftIso.hom
  have h : quantumDimension k (mapPairings k F p).liftIso.hom = quantumDimension k p.liftIso.hom := by
    let := p.forward
    let := p.backward
    exact (pairings_trace k _).trans ((pairingTrace_map k F (a := p.forward) (b := p.backward)).trans
      (pairings_trace k _).symm)
  unfold mapLift
  rw [← hc, F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp]
  change quantumDimensionLinear k _ (c • _) = quantumDimensionLinear k _ a
  rw [← ha, map_smul, map_smul, quantumDimensionLinear_apply, quantumDimensionLinear_apply, h]

attribute [local instance] FusionCategory.reverseTensor

/-- A paired dual of Y in C becomes a paired object in the tensor opposite. -/
def oppositePairings (p : Pairings X) : Pairings (mop p.dual) where
  dual := mop X
  forward := letI := p.forward; reverseExactPairing _ _
  backward := letI := p.backward; reverseExactPairing _ _

/-- Lift on the second factor. Transpose the endomorphism of the dual object
and reverse tensor order, retaining its closed trace. -/
def oppositeLift (a : X ⟶ (doubleDual C).obj X) :
    mop p.dual ⟶ (doubleDual Cᴹᵒᵖ).obj (mop p.dual) := by
  letI := p.left
  exact ((@rightAdjointMateEquiv C _ _ p.dual p.dual p.left p.left).symm (a ≫ p.liftIso.inv)).mop ≫
    (oppositePairings k p).liftIso.hom

private theorem mate_smul (k : Type*) [Field k] {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [Linear k D]
    [MonoidalPreadditive D] [MonoidalLinear k D] (Y : D) [HasRightDual Y] (r : k) :
    (rightAdjointMateEquiv Y Y) (r • 𝟙 Y) = r • 𝟙 (Yᘁ : D) := by
  rw [rightAdjointMateEquiv_apply]
  simp [rightAdjointMate]

/-- Reflection in the tensor opposite preserves this closed trace. -/
theorem oppositeLift_trace [IsAlgClosed k] [Simple X] (a : X ⟶ (doubleDual C).obj X) :
    quantumDimension k (oppositeLift k p a) = quantumDimension k a := by
  let q := oppositePairings k p
  have h : quantumDimension k q.liftIso.hom = quantumDimension k p.liftIso.hom := by
    rw [pairings_trace, pairings_trace]
    apply (pairingTrace_eq_iff k _ _ _).mpr
    exact congrArg Quiver.Hom.mop (pairingTrace_asHom k p.forward p.backward)
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k (a ≫ p.liftIso.inv)
  have ha : c • p.liftIso.hom = a := by simpa [Linear.smul_comp] using hc =≫ p.liftIso.hom
  have hg : (@rightAdjointMateEquiv C _ _ p.dual p.dual p.left p.left).symm (a ≫ p.liftIso.inv) = c • 𝟙 p.dual := by
    apply (@rightAdjointMateEquiv C _ _ p.dual p.dual p.left p.left).injective
    rw [Equiv.apply_symm_apply, ← hc]
    exact (@mate_smul k _ C _ _ _ _ _ _ p.dual p.left c).symm
  change quantumDimension k (_ ≫ q.liftIso.hom) = _
  rw [hg]
  change quantumDimensionLinear k _ ((c • 𝟙 _) ≫ q.liftIso.hom) = quantumDimensionLinear k _ a
  rw [Linear.smul_comp, Category.id_comp, ← ha, map_smul, map_smul, quantumDimensionLinear_apply,
    quantumDimensionLinear_apply, h]

/-- On a simple object the trace distinguishes all maps to the double dual. -/
theorem trace_injective [IsAlgClosed k] [Simple X] (s : X ≅ (doubleDual C).obj X) :
    Function.Injective (quantumDimensionLinear k X) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k (a ≫ s.inv)
  have eq : c • s.hom = a := by simpa [Linear.smul_comp] using hc =≫ s.hom
  rw [← eq, map_smul, quantumDimensionLinear_apply, smul_eq_mul] at h
  rw [← eq, (mul_eq_zero.mp h).resolve_right (simple_quantumDimension_ne_zero k s), zero_smul]

end CatLib.CanonicalAlgebra
