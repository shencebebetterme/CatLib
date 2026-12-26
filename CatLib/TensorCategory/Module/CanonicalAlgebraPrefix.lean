/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:05:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraFusion
public import CatLib.TensorCategory.Module.CanonicalAlgebraPrefixTrace

/-! # EGNO 7.21.5 in the book's prefix-dual notation

The second label Z is the prefix dual of the first label. Thus φ goes from
Z to its second prefix dual and ψ goes to its fourth prefix dual. The two
ordinary left traces are taken on φ⁻¹ and ψ⁻¹ ≫ φ, respectively.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false


open FusionCenter Limits MonoidalOpposite
open scoped CategoryTheory.Prod
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual
attribute [local instance] FusionCategory.reverseTensor FiniteAbelianCategory.finite_simples Fintype.ofFinite

section Traces
variable (k : Type*) [Field k] [IsAlgClosed k] {D : Type*} [Category* D] [FusionCategory k D]
  {U : D} [Simple U]
local notation "DD" => doubleDual D

/-- For simple consecutive objects, the trace product has its squared-norm
value if and only if the product for both inverse mates has that value. -/
theorem mate_product_iff (φ : U ≅ (DD).obj U) (v : U ≅ (DD).obj ((DD).obj U)) :
    quantumDimension k φ.hom * quantumDimension k (v.hom ≫ (DD).map φ.inv) = squaredNormOfIso k φ ↔
    quantumDimension k (rightAdjointMate φ.inv) *
      quantumDimension k (rightAdjointMate (v.inv ≫ φ.hom)) = squaredNormOfIso k φ := by
  let t := φ.symm ≪≫ v
  have := Simple.of_iso φ.symm
  have := simple_rightDual k U
  have := simple_rightDual k ((DD).obj U)
  have cyclic : quantumDimension k (v.hom ≫ (DD).map φ.inv) = quantumDimension k t.hom :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := D)).symm (leftQuantumTrace_cyclic φ.inv v.hom).symm
  rw [cyclic]
  have hx : quantumDimension k φ.hom * quantumDimension k (rightAdjointMate φ.inv) = squaredNormOfIso k φ :=
    (squaredNormOfIso_eq k φ).symm
  have hy : quantumDimension k t.hom * quantumDimension k (rightAdjointMate (v.inv ≫ φ.hom)) = squaredNormOfIso k φ :=
    (squaredNormOfIso_eq k t).symm.trans (squaredNormOfIso_congr k φ φ t).symm
  have hn : squaredNormOfIso k φ ≠ 0 := by
    rw [← hx]
    exact mul_ne_zero (simple_quantumDimension_ne_zero k φ) (simple_quantumDimension_ne_zero k (dualIso φ).symm)
  have eq : (quantumDimension k φ.hom * quantumDimension k t.hom) *
      (quantumDimension k (rightAdjointMate φ.inv) * quantumDimension k (rightAdjointMate (v.inv ≫ φ.hom))) =
      squaredNormOfIso k φ * squaredNormOfIso k φ := by rw [mul_mul_mul_comm, hx, hy]
  constructor
  · intro h
    rw [h] at eq
    exact mul_left_cancel₀ hn eq
  · intro h
    rw [h] at eq
    exact mul_right_cancel₀ hn eq
end Traces

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C E : Type (u+1)}
  [Category.{u} C] [Category.{u} E] [FusionCategory k C] [FusionCategory k E]
  (P : DeligneTensorProduct.{u,u+1} k C Cᴹᵒᵖ E) [P.tensor.obj.Monoidal]

local notation "L" => Prod.sectL C (𝟙_ Cᴹᵒᵖ) ⋙ P.tensor.obj
local notation "R" => Prod.sectR (𝟙_ C) Cᴹᵒᵖ ⋙ P.tensor.obj
local notation "F" => doubleDual Cᴹᵒᵖ
variable (i : SimpleClass C)
local notation "Z" => mop i.rep
local notation "W" => Functor.obj L (i.repᘁ) ⊗ Functor.obj R (mop i.rep)

/-- In prefix coordinates the variable fourth-dual map belongs to the
second label of X ⊠ *X, as it does in EGNO. -/
def prefixCoordinate (s : i.rep ≅ (doubleDual C).obj i.rep)
    (φ : (Z) ≅ (F).obj (Z)) (v : (Z) ≅ (F).obj ((F).obj (Z))) :
    (W) ⟶ (doubleDual E).obj (W) := by
  let p := diagonalPairings k i s
  exact (mapLift k L p (liftBack k p φ.hom) ⊗ₘ
    mapLift k R (oppositePairings k p) (v.hom ≫ (F).map φ.inv)) ≫ (doubleDualTensor _ _).hom

theorem prefixCoordinate_trace (s : i.rep ≅ (doubleDual C).obj i.rep)
    (φ : (Z) ≅ (F).obj (Z)) (v : (Z) ≅ (F).obj ((F).obj (Z))) :
    quantumDimension k (prefixCoordinate k P i s φ v) =
    quantumDimension k φ.hom * quantumDimension k (v.hom ≫ (F).map φ.inv) := by
  let := simple_rightDual k i.rep
  let : Simple (Z) := simple_obj (mopEquiv C).functor i.rep
  let : (L).Additive := P.tensor.additiveLeft _
  let : (R).Additive := P.tensor.additiveRight _
  let : (L).Linear k := (P.tensor.property.1 _).2
  let : (R).Linear k := (P.tensor.property.2 _).2
  let p := diagonalPairings k i s
  let : Simple (mop p.dual) := inferInstanceAs (Simple (Z))
  unfold prefixCoordinate
  rw [quantumDimension_tensor, mapLift_trace, mapLift_trace, liftBack_trace]

private theorem reverse_norm (s : i.rep ≅ (doubleDual C).obj i.rep) (φ : (Z) ≅ (F).obj (Z)) :
    squaredNormOfIso k φ = squaredNormOfIso k s := by
  let := simple_rightDual k i.rep
  let : Simple (Z) := simple_obj (mopEquiv C).functor i.rep
  let p := diagonalPairings k i s
  let q := oppositePairings k p
  let : Simple (mop p.dual) := inferInstanceAs (Simple (Z))
  have left : pairingTrace k q.forward q.backward = pairingTrace k p.forward p.backward :=
    (pairingTrace_eq_iff k _ _ _).mpr (congrArg Quiver.Hom.mop (pairingTrace_asHom k p.forward p.backward))
  have right : pairingTrace k q.backward q.forward = pairingTrace k p.backward p.forward :=
    (pairingTrace_eq_iff k _ _ _).mpr (congrArg Quiver.Hom.mop (pairingTrace_asHom k p.backward p.forward))
  rw [← pairingNorm_eq k q.forward q.backward φ, pairingNorm, left, right, ← pairingNorm_reverse k s]
  exact mul_comm _ _

variable [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  (orbit : exteriorPair k P ⋙ actionRight E (𝟙_ C) ≅ tensor C)
local notation "A" => fusionObject (C := E) k (𝟙_ C) (𝟙_ C)

/-- The literal trace condition in Lemma 7.21.5, with φ⁻¹ and φ ∘ ψ⁻¹ in
the original category and both traces taken on prefix double duals. -/
theorem fusion_prefix_iff (s : i.rep ≅ (doubleDual C).obj i.rep)
    (φ : (Z) ≅ (F).obj (Z)) (ψ : (Z) ≅ (F).obj ((F).obj (Z)))
    (a : (W) ⟶ (A)) (b : (A) ⟶ (W)) (split : a ≫ b = 𝟙 _) :
    a ≫ (fusionComparison k P orbit).hom ≫ (doubleDual E).map b = prefixCoordinate k P i s φ ψ ↔
      prefixTrace k φ.inv.unmop * prefixTrace k ((ψ.inv ≫ φ.hom).unmop) = squaredNormOfIso k s := by
  let := simple_rightDual k i.rep
  let : Simple (Z) := simple_obj (mopEquiv C).functor i.rep
  let : Simple (W) := Simple.of_iso (diagonalLabelIso k P (mopEquiv C) i i).symm
  have h := exterior_component k P (mopEquiv C) (fusionWitness (C := E) k (𝟙_ C) (𝟙_ C))
    (fusionRegularIso k P orbit) (HopfBimodule.leftSection (exteriorPair k P) orbit).app
    (HopfBimodule.rightSection (exteriorPair k P) orbit).app i s a b split
  change quantumDimension k (a ≫ (fusionComparison k P orbit).hom ≫ (doubleDual E).map b) = _ at h
  rw [prefixTrace_eq_mate k φ.inv, prefixTrace_eq_mate k (X := ((F).obj (Z)).unmop) (ψ.inv ≫ φ.hom),
    ← reverse_norm k i s φ, ← mate_product_iff k φ ψ, reverse_norm k i s φ, ← prefixCoordinate_trace k P i s φ ψ, ← h]
  exact ⟨fun eq => congrArg (quantumDimension k) eq.symm, fun eq =>
    trace_injective k (simpleLift k (W)) eq.symm⟩

/-- The prefix-dual family exists uniquely: it is the canonical fourth-dual
family in the category with reversed tensor product. -/
theorem fusion_prefix_eq_iff (s : i.rep ≅ (doubleDual C).obj i.rep)
    (φ : (Z) ≅ (F).obj (Z)) (ψ : (Z) ≅ (F).obj ((F).obj (Z)))
    (a : (W) ⟶ (A)) (b : (A) ⟶ (W)) (split : a ≫ b = 𝟙 _) :
    a ≫ (fusionComparison k P orbit).hom ≫ (doubleDual E).map b = prefixCoordinate k P i s φ ψ ↔
      ψ.hom = (canonicalFourthDual (C := Cᴹᵒᵖ) k).hom.app (Z) := by
  let : Simple (Z) := simple_obj (mopEquiv C).functor i.rep
  rw [fusion_prefix_iff k P i orbit s φ ψ a b split, prefixTrace_eq_mate k φ.inv,
    prefixTrace_eq_mate k (X := ((F).obj (Z)).unmop) (ψ.inv ≫ φ.hom), ← reverse_norm k i s φ,
    ← mate_product_iff k φ ψ, canonicalFourthDual_app_iff k φ ψ]

end CatLib.CanonicalAlgebra
