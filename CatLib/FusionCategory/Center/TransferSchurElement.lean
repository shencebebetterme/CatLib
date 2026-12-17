/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:39:22 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.CentralSchurRatio
public import Mathlib.LinearAlgebra.Trace

/-! # The Schur element of a transfer representation

The pivotal trace on the induced unit pairs the transfer basis with its
dual basis. The linear functional given by the trace on a multiplicity
space is represented by a central element for this pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

local notation "U" => centralInductionObj (C := C) ℂ (𝟙_ C)

/-- Matrix trace of postcomposition on the multiplicity space. -/
def multiplicityTrace (Z : Center C) : (U ⟶ U) →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ (Z ⟶ U)).comp (Linear.comp (S := ℂ) Z U U).flip

theorem multiplicityTrace_cyclic (Z : Center C) (a b : U ⟶ U) :
    multiplicityTrace Z (a ≫ b) = multiplicityTrace Z (b ≫ a) := by
  have comp (a b : U ⟶ U) : Linear.rightComp ℂ Z (a ≫ b) =
      Linear.rightComp ℂ Z b * Linear.rightComp ℂ Z a := LinearMap.ext (fun s => (Category.assoc s a b).symm)
  change LinearMap.trace ℂ _ (Linear.rightComp ℂ Z _) = LinearMap.trace ℂ _ (Linear.rightComp ℂ Z _)
  rw [comp,comp,LinearMap.trace_mul_comm]

/-- Trace of a primitive rank-one matrix on Hom(Z,I(1)). -/
theorem multiplicityTrace_retract (Z : Center C) [Simple Z] (s : Z ⟶ U) (t : U ⟶ Z)
    (st : s ≫ t = 𝟙 Z) : multiplicityTrace Z (t ≫ s) = 1 := by
  let S := Linear.rightComp ℂ Z s
  let T := Linear.rightComp ℂ Z t
  have a : Linear.rightComp ℂ Z (t ≫ s) = S.comp T := LinearMap.ext (fun x => (Category.assoc x t s).symm)
  have b : T.comp S = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (x ≫ s) ≫ t = x
    rw [Category.assoc,st,Category.comp_id]
  change LinearMap.trace ℂ _ (Linear.rightComp ℂ Z _) = _
  rw [a,LinearMap.trace_comp_comm',b,LinearMap.trace_id,finrank_endomorphism_simple_eq_one ℂ Z,Nat.cast_one]

def transferSchurElement (p : PivotalStructure C) (Z : Center C) : U ⟶ U :=
  ∑ i : SimpleClass C, multiplicityTrace Z (transferEnd ℂ p (fusionDualClass ℂ i).rep) • transferEnd ℂ p i.rep

/-- The Schur element represents the matrix trace in the pivotal trace pairing. -/
theorem transferSchur_pair (p : PivotalStructure C) (Z : Center C) (a : U ⟶ U) :
    underlyingPivotalTrace ℂ p U (a ≫ transferSchurElement p Z) =
      pivotalDimension ℂ p (U).1 * multiplicityTrace Z a := by
  classical
  let T := transferBasis p
  let tr := underlyingPivotalTrace ℂ p (U)
  let D := pivotalDimension ℂ p (U).1
  have pair (j i : SimpleClass C) : tr (transferEnd ℂ p j.rep ≫ transferEnd ℂ p i.rep) =
      if i=fusionDualClass ℂ j then D else 0 := transferPairing p i j
  have basis (j : SimpleClass C) : tr (T j ≫ transferSchurElement p Z) = D * multiplicityTrace Z (T j) := by
    simp only [T,transferBasis_apply,transferSchurElement,Preadditive.comp_sum,Linear.comp_smul,
      map_sum,map_smul,smul_eq_mul,pair, mul_ite,mul_zero,Finset.sum_ite_eq', Finset.mem_univ,ite_true,
      fusionDualClass_involutive ℂ j]
    exact mul_comm ..
  rw [← T.sum_repr a]
  change tr _ = D * multiplicityTrace Z _
  simp only [Preadditive.sum_comp,Linear.smul_comp,map_sum,map_smul,basis,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem trace_cyc (p : PivotalStructure C) (a b : U ⟶ U) :
    underlyingPivotalTrace ℂ p U (a ≫ b) = underlyingPivotalTrace ℂ p U (b ≫ a) := by
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
  change leftQuantumTrace ((a.f ≫ b.f) ≫ p.iso.hom.app _) =
    leftQuantumTrace ((b.f ≫ a.f) ≫ p.iso.hom.app _)
  rw [Category.assoc,leftQuantumTrace_cyclic,Category.assoc,← p.iso.hom.naturality,Category.assoc]
  rfl

private theorem tracePair_ext (p : PivotalStructure C) (a b : U ⟶ U)
    (h : ∀ x : U ⟶ U, underlyingPivotalTrace ℂ p U (x ≫ a) = underlyingPivotalTrace ℂ p U (x ≫ b)) :
    a=b := by
  classical
  let T := transferBasis p
  let tr := underlyingPivotalTrace ℂ p (U)
  let D := pivotalDimension ℂ p (U).1
  have nd : D ≠ 0 := fun z => (inductionEnd_unit_dimension_pos (C := C) p).ne' (congrArg Complex.re z)
  apply T.repr.injective
  ext i
  let j := fusionDualClass ℂ i
  have pair (k : SimpleClass C) : tr (T j ≫ T k) = if k=i then D else 0 := by
    simpa only [T,transferBasis_apply,j,fusionDualClass_involutive ℂ i] using transferPairing p k j
  have val (a : U ⟶ U) : tr (T j ≫ a) = T.repr a i * D := by
    conv_lhs => rw [← T.sum_repr a]
    simp only [Preadditive.comp_sum,Linear.comp_smul,map_sum,map_smul,smul_eq_mul,pair,
      mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact mul_right_cancel₀ nd ((val a).symm.trans ((h (T j)).trans (val b)))

theorem transferSchur_central (p : PivotalStructure C) (Z : Center C) (a : U ⟶ U) :
    transferSchurElement p Z ≫ a = a ≫ transferSchurElement p Z := by
  apply tracePair_ext p
  intro x
  rw [← Category.assoc,trace_cyc,← Category.assoc,transferSchur_pair,
    ← Category.assoc,transferSchur_pair,multiplicityTrace_cyclic]

private theorem trace_retract (p : PivotalStructure C) (Z : Center C) (s : Z ⟶ U) (t : U ⟶ Z)
    (st : s ≫ t = 𝟙 Z) : underlyingPivotalTrace ℂ p U (t ≫ s) = pivotalDimension ℂ p Z.1 := by
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
  change leftQuantumTrace ((t.f ≫ s.f) ≫ p.iso.hom.app U.1) = p.dim Z.1
  rw [Category.assoc,leftQuantumTrace_cyclic]
  have hn : t.f ≫ p.iso.hom.app Z.1 = p.iso.hom.app U.1 ≫ (doubleDual C).map t.f :=
    p.iso.hom.naturality t.f
  rw [Category.assoc,← hn,← Category.assoc,← Center.comp_f,st,Center.id_f,Category.id_comp]
  rfl

/-- The Schur element of a simple constituent acts on its entire
multiplicity space by its central Schur value. -/
theorem transferSchur_action (p : PivotalStructure C) (hs : p.IsSpherical)
    (Z : Center C) [Simple Z] (s : Z ⟶ U) (t : U ⟶ Z) (st : s ≫ t = 𝟙 Z) (v : Z ⟶ U) :
    v ≫ transferSchurElement p Z = centralSchurValue p Z • v := by
  let Y := transferSchurElement p Z
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  let d := pivotalDimension ℂ p Z.1
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ (s ≫ Y ≫ t)
  have line : s ≫ Y = c • s := by
    calc
      _ = s ≫ ((t ≫ s) ≫ Y) := by rw [← Category.assoc,← Category.assoc,st,Category.id_comp]
      _ = (s ≫ Y ≫ t) ≫ s := by rw [← transferSchur_central p Z]; simp only [Y,Category.assoc]
      _ = _ := by rw [← hc,Linear.smul_comp,Category.id_comp]
  have formula : c*d = D := by
    have h := transferSchur_pair p Z (t ≫ s)
    change underlyingPivotalTrace ℂ p U ((t ≫ s) ≫ Y) = _ at h
    rw [Category.assoc,line,Linear.comp_smul,map_smul,smul_eq_mul,trace_retract p Z s t st,
      multiplicityTrace_retract Z s t st,mul_one] at h
    exact h.trans (CharacterProjector.induction_unit_sum_sq p hs)
  have nD : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  have nd : d ≠ 0 := right_ne_zero_of_mul (formula ▸ nD)
  have value : c = centralSchurValue p Z := (eq_div_iff nd).mpr formula
  calc
    _ = s ≫ ((t ≫ v) ≫ Y) := by rw [← Category.assoc,← Category.assoc,st,Category.id_comp]
    _ = (s ≫ Y ≫ t) ≫ v := by rw [← transferSchur_central p Z]; simp only [Y,Category.assoc]
    _ = _ := by rw [← hc,Linear.smul_comp,Category.id_comp,value]

end CatLib.InducedUnit
