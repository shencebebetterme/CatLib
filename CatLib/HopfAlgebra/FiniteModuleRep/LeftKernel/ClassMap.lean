/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:14:13 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.IntegralTest
public import CatLib.HopfAlgebra.HigherIndicators.InducedCharacter

/-! # The adjoint representation as the central induction of the unit -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open CategoryTheory Coalgebra FiniteModuleRep HopfAlgebra MonoidalCategory QuantumDouble
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H
variable {Z : Center (FiniteModuleRep k H)} (p : Z.1 ⟶ 𝟙_ (FiniteModuleRep k H))
local notation "L" => regular k H

def contraction : H ⊗[k] Z.1.V →ₗ[k] H :=
  ((L ◁ p) ≫ (ρ_ L).hom).hom.hom

@[simp] theorem contraction_tmul (x : H) (z : Z.1.V) :
    contraction p (x ⊗ₜ[k] z) = (show k from p.hom.hom z) • x := rfl

def classMap : Z.1.V →ₗ[k] H := contraction p ∘ₗ coaction k H Z

theorem classMap_counit (z : Z.1.V) : counit (R := k) (classMap p z) = p.hom.hom z := by
  have aux (t : H ⊗[k] Z.1.V) : counit (R := k) (contraction p t) =
      p.hom.hom (contract k H Z.1.V (counit (R := k)) t) := by
    induction t with
    | tmul x y =>
      change counit (R := k) ((show k from p.hom.hom y) • x) =
        (show k from p.hom.hom (counit (R := k) x • y))
      rw [map_smul,map_smul]
      exact mul_comm _ _
    | add x y hx hy => simp only [map_add,hx,hy]
  rw [classMap,LinearMap.comp_apply,aux,coaction_counit]

theorem classMap_comul (z : Z.1.V) :
    comul (R := k) (classMap p z) =
      TensorProduct.map LinearMap.id (classMap p) (coaction k H Z z) := by
  have aux : TensorProduct.map (LinearMap.id : H →ₗ[k] H) (classMap p) =
      TensorProduct.map LinearMap.id (contraction p) ∘ₗ (coaction k H Z).lTensor H := by
    ext x y
    rfl
  rw [aux]
  change comul (contraction p (coaction k H Z z)) =
    TensorProduct.map LinearMap.id (contraction p)
      ((coaction k H Z).lTensor H (coaction k H Z z))
  rw [← coaction_coassoc]
  generalize coaction k H Z z = t
  induction t with
  | tmul x y =>
    rw [contraction_tmul,map_smul,LinearMap.rTensor_tmul]
    generalize comul (R := k) x = s
    induction s with
    | tmul a b => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb,smul_add]
  | add a b ha hb => simp only [map_add,ha,hb]

theorem classMap_leg (z : Z.1.V) (f : Module.Dual k H) :
    leg f (classMap p z) = classMap p (slice f (coaction k H Z z)) := by
  rw [leg,LinearMap.comp_apply,classMap_comul,slice_map]

theorem classMap_action (z : Z.1.V) (a : H) :
    classMap p (Z.1.ρ a z) = HigherIndicator.adjointAverage (ℛ k a) (classMap p z) := by
  rw [classMap,LinearMap.comp_apply,coaction_action_single k H Z a z (ℛ k a),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let g : L ⊗ Z.1 ⟶ L := (L ◁ p) ≫ (ρ_ L).hom
  refine (g.comm _ _).trans ?_
  change (ℛ k a).left i * contraction p (TensorProduct.map _ _ (coaction k H Z z)) =
    (ℛ k a).left i * (contraction p (coaction k H Z z) * _)
  congr 1
  generalize coaction k H Z z = t
  induction t with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add,hx,hy,add_mul]

theorem classMap_natural {W : Center (C)} (g : W ⟶ Z) (w : W.1.V) :
    classMap p (g.f.hom.hom w) = classMap (Z := W) (g.f ≫ p) w := by
  simp only [classMap,LinearMap.comp_apply,coaction_naturality]
  generalize coaction k H W w = t
  induction t with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Normal left coideal subspaces are the submodules for the double
action. Here the two tests are stability under the dual leg and under
the left adjoint action. -/
structure Normal (V : Submodule k H) : Prop where
  stable : Stable V
  adjoint : ∀ x ∈ V, ∀ a : H, HigherIndicator.adjointAverage (ℛ k a) x ∈ V

def Minimal (V : Submodule k H) : Prop :=
  Normal V ∧ V ≠ ⊥ ∧ ∀ W : Submodule k H, Normal W → W ≠ ⊥ → W ≤ V → W = V

theorem classMap_normal : Normal (LinearMap.range (classMap p)) where
  stable := by
    rintro _ ⟨z,rfl⟩ f
    exact ⟨_,(classMap_leg p z f).symm⟩
  adjoint := by
    rintro _ ⟨z,rfl⟩ a
    exact ⟨_,classMap_action p z a⟩

theorem Normal.double {V : Submodule k H} (h : Normal V) {z : Z.1.V}
    (hz : classMap p z ∈ V) (d : reconstructed k H) :
    classMap p ((d.asHom.app Z).hom z) ∈ V := by
  obtain ⟨t,rfl⟩ := (ordered_bijective k H).2 d
  induction t with
  | tmul a f =>
    rw [ordered_apply,classMap_action]
    apply h.adjoint
    exact (classMap_leg p z (dualCopAntipode k H f).ofConv) ▸
      h.stable _ hz (dualCopAntipode k H f).ofConv
  | add x y hx hy =>
    rw [map_add]
    change classMap p ((_ : Z.1.V) + _) ∈ V
    rw [map_add]
    exact V.add_mem hx hy

open CentralEnd

theorem exists_classMap :
    ∃ (W : Center (C)) (q : W.1 ⟶ 𝟙_ (C)), Function.Bijective (classMap q) := by
  let := FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k H)
  let := CatLib.FiniteModuleRep.finiteRigid (k := k) (H := H)
  choose E ev bij using fun V : C => exists_end k V
  let P := ofBijective E ev bij
  let B := 𝟙_ (C)
  let W := centralInductionObj P B
  let q := endCounit P B
  let e := (((regularHomEquiv k H (P.obj B)).symm.toEquiv.trans (P.homEquiv L B)).trans
    (regularNatEquiv k H B).toEquiv).trans (TensorProduct.rid k H).toEquiv
  refine ⟨W,q,?_⟩
  have he : ∀ z : W.1.V, classMap q z = e z := by
    intro z
    have h := crossing_endCounit P W.2 (endCrossing_evaluation P B) L
    have w := congrArg (fun g : (P.obj B) ⊗ L ⟶ L ⊗ B => g.hom.hom (z ⊗ₜ[k] (1 : H))) h
    let f := (regularHomEquiv k H (P.obj B)).symm z
    refine (congrArg (TensorProduct.rid k H) w).trans ?_
    change _ = TensorProduct.rid k H (((P.homEquiv L B f).app L).hom.hom ((1 : H) ⊗ₜ[k] (1 : H)))
    rw [P.homEquiv_app]
    change _ = TensorProduct.rid k H (((P.ev B).app L).hom.hom (f.hom.hom (1 : H) ⊗ₜ[k] (1 : H)))
    rw [show f.hom.hom (1 : H) = z from (regularHomEquiv k H _).apply_symm_apply z]
    rfl
  exact (funext he).symm ▸ e.bijective

end CatLib.LeftCoideal
