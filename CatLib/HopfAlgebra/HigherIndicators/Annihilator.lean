/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:23:11 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.HigherIndicators.Generated
public import CatLib.HopfAlgebra.Kernel
public import CatLib.HopfAlgebra.FiniteModuleRep.Block

/-! # The largest Hopf ideal annihilating a representation -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Limits Coalgebra FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance jointFusion : FusionCategory k (C) := semisimpleFusion k H
variable [Fintype (SimpleClass (FiniteModuleRep k H))]

variable (X : FiniteModuleRep k H)
local notation "B" => fusionBasedRingData («C» := FiniteModuleRep k H) k
local notation "b" => fusionClassBasis («C» := FiniteModuleRep k H) k
local notation "x₀" => fusionObjectClass k X
local notation "P" => tensorPowerObject X
local notation "G" => FiniteModuleRep.forget k H

local notation "S" => generated k X
local notation "Q" => quotient k (S)

section
omit [FiniteDimensional k H] [IsAlgClosed k] [IsSemisimpleRing H]
    [Fintype (SimpleClass (FiniteModuleRep k H))]

variable {J : Ideal H} [Ideal.IsHopfIdeal k J]

theorem tensor_annihilator (Y : C) (hX : ∀ a ∈ J, X.ρ a = 0)
    (hY : ∀ a ∈ J, Y.ρ a = 0) (a : H) (ha : a ∈ J) :
    (X ⊗ Y).ρ a = 0 := by
  let I := J.restrictScalars k
  change (X.tensor Y).ρ a = 0
  apply TensorProduct.ext'
  intro x y
  refine (tensor_ρ_apply_tmul X Y a x y).trans ?_
  let p := I.liftQ (X.eval x) (fun z hz => by
    rw [LinearMap.mem_ker, eval_apply, hX z hz]; rfl)
  let q := I.liftQ (Y.eval y) (fun z hz => by
    rw [LinearMap.mem_ker, eval_apply, hY z hz]; rfl)
  have e := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I) ha
  have w := congrArg (TensorProduct.map p q) e
  rw [map_zero, TensorProduct.map_map] at w
  exact w

theorem power_annihilator (h : ∀ a ∈ J, X.ρ a = 0) (n : ℕ) :
    ∀ a ∈ J, ((P) n).ρ a = 0 := by
  induction n with
  | zero =>
    intro a ha
    change (FiniteModuleRep.unit k H).ρ a = 0
    change (Algebra.ofId k (Module.End k k)) (counit (R := k) a) = 0
    rw [Submodule.IsCoideal.counit_eq_zero
      (I := J.restrictScalars k) ha, map_zero]
  | succ n ih => exact tensor_annihilator k X ((P) n) h ih

end

def joint : Ideal H := (TwoSidedIdeal.ker (Q)).asIdeal

instance joint_two_sided : (joint k X).IsTwoSided := by unfold joint; infer_instance

instance joint_hopf : Ideal.IsHopfIdeal k (joint k X) :=
  isHopfIdeal_ker_of_surjective (Q) (quotient_surjective k (S))

theorem joint_iff (a : H) : a ∈ joint k X ↔ ∀ n, ((P) n).ρ a = 0 :=
  (TwoSidedIdeal.mem_ker (Q)).trans (kernel k X a)

theorem joint_annihilates (a : H) (h : a ∈ joint k X) : X.ρ a = 0 := by
  have e := (TwoSidedIdeal.mem_ker (Q)).mp h
  exact congrArg (fun t : image k (S) => (t.asHom.app ⟨X, mem k X⟩).hom) e

/-- KSZ Lemma 5.1. The intersection includes the tensor unit. -/
theorem joint_greatest :
    IsGreatest {J : Ideal H | J.IsTwoSided ∧ Ideal.IsHopfIdeal k J ∧ ∀ a ∈ J, X.ρ a = 0}
      (joint k X) := by
  refine ⟨⟨inferInstance, inferInstance, joint_annihilates k X⟩, ?_⟩
  rintro J ⟨_, hJ, h⟩ a ha
  exact (joint_iff k X a).mpr fun n => power_annihilator k X h n a ha


theorem acts_iff (a : H) : a ∈ joint k X ↔ ∀ i, (S).mem i → i.rep.ρ a = 0 := by
  constructor
  · rintro h i ⟨n,hn⟩
    simpa using simple_scalar k X (i := i) (n := n) (a := a) (z := 0) hn
      (by simpa using (joint_iff k X a).mp h n)
  · intro h
    apply (TwoSidedIdeal.mem_ker (Q)).mpr
    rw [← map_zero (Q)]
    exact quotient_ext k X fun i hi => by rw [h i hi, map_zero]

theorem generated_iff (i : SimpleClass (C)) :
    (S).mem i ↔ ∀ a ∈ joint k X, i.rep.ρ a = 0 := by
  refine ⟨fun hi a ha => (acts_iff k X a).mp ha i hi, fun h => ?_⟩
  by_contra hi
  let p (j : SimpleClass (C)) : Module.End k j.rep.V := if (S).mem j then 0 else 1
  obtain ⟨a,ha⟩ := (simpleBlocks k H).surjective p
  have e (j) : j.rep.ρ a = p j := by
    rw [← ha]
    exact LinearMap.ext fun v => (simpleBlocks_apply k H a j v).symm
  have w := h a ((acts_iff k X a).mpr fun j hj => by rw [e]; simp [p,hj])
  have := fiber_nontrivial (Simple.not_isZero i.rep)
  rw [e, show p i = 1 from ite_eq_right hi] at w
  exact one_ne_zero w

/-- There is no nonzero Hopf ideal contained in the annihilator of X. -/
def InnerFaithful : Prop :=
  ∀ J : Ideal H, J.IsTwoSided → Ideal.IsHopfIdeal k J → (∀ a ∈ J, X.ρ a = 0) → J = ⊥

theorem innerFaithful_iff_joint : InnerFaithful k X ↔ joint k X = ⊥ := by
  refine ⟨fun h => h _ inferInstance inferInstance (joint_annihilates k X), ?_⟩
  intro h J ht hj hX
  exact bot_unique (((joint_greatest k X).2 ⟨ht,hj,hX⟩).trans h.le)

theorem innerFaithful_iff_generates :
    InnerFaithful k X ↔ (B).toPositiveBasis.PowerGenerates (x₀) := by
  rw [innerFaithful_iff_joint]
  constructor
  · intro h i
    change (S).mem i
    rw [generated_iff, h]
    intro a ha
    rw [show a = 0 from ha, map_zero]
  · intro h
    refine bot_unique ?_
    intro a ha
    change a = 0
    apply (simpleBlocks k H).injective
    ext i v
    rw [simpleBlocks_apply, (acts_iff k X a).mp ha i (h i), map_zero]
    rfl

end CatLib.HopfImage
