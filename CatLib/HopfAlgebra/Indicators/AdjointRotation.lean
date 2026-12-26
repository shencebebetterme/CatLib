/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:24:19 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.Indicators.Adjoint
public import CatLib.HopfAlgebra.Indicators.InvariantWords
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Augmentation

/-! # Adjoint indicators and the trace on the algebra center -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator.Adjoint
open CategoryTheory MonoidalCategory HopfAlgebra Coalgebra FiniteModuleRep QuantumDouble
open FusionCenter FusionCenter.PivotalPair LeftCoideal HigherIndicator
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
local notation "S" => antipode k (A := H)
local notation "Δ" => comul (R := k) (A := H)

theorem fixed_iff (x : H) :
    (∀ h : H, adjointAverage (ℛ k h) x = counit (R := k) h • x) ↔
      x ∈ Subalgebra.center k H := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro e h
    rw [← LeftCoideal.move h x (ℛ k h)]
    simp only [e,smul_mul_assoc,← mul_smul_comm,← Finset.mul_sum,sum_counit_smul]
  · intro e h
    have t := congrArg (fun b => x * b) (sum_mul_antipode_eq_algebraMap_counit (ℛ k h))
    rw [Finset.mul_sum,← Algebra.commutes,← Algebra.smul_def] at t
    simpa only [adjointAverage,← mul_assoc,e] using t

variable [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid

variable {I : FiniteModuleRep k H ⥤ Center (FiniteModuleRep k H)} (a : Center.forget _ ⊣ I)
local notation "Z" => I.obj (𝟙_ (C))
local notation "p" => a.counit.app (𝟙_ (C))
local notation "A" => adjoint a

variable (k H) in
def antipodeEquiv :
    H ≃ₗ[k] H := LinearEquiv.ofBijective S (finite_antipode_bijective k H)

theorem pivotal_value (z : (Z).1.V) :
    coordinates a (bidualAutomorphism (A).lift z) = S (S (coordinates a z)) := by
  apply (Module.evalEquiv k H).injective
  apply LinearMap.ext
  intro q
  let f := q ∘ₗ (coordinates a).toLinearMap
  have e := (Module.evalEquiv k (Z).1.V).apply_symm_apply
    (show Module.Dual k (Module.Dual k (Z).1.V) from (A).lift.hom.hom.hom z)
  exact (DFunLike.congr_fun e f).trans (pivotal a z q)

theorem pivotal_inverse (z : (Z).1.V) :
    coordinates a ((bidualAutomorphism (A).lift).symm z) =
      (antipodeEquiv k H).symm ((antipodeEquiv k H).symm (coordinates a z)) := by
  apply (antipodeEquiv k H).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (antipodeEquiv k H).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (pivotal_value a _).symm.trans (congrArg (coordinates a) (LinearEquiv.apply_symm_apply _ _))

/-- Shimizu, Proposition 7.2. The winding is an arbitrary integer. -/
theorem trace_rotation (m : ℕ) (r : ℤ) :
    positive k (A) m r = LinearMap.trace k _ (invariantRotation (A) m ^ r).toLinearMap :=
  trace_invariantRotation _ _ _

/-- Characteristic-free criterion, including the converse by bijectivity of S. -/
theorem central_iff (x : H) :
    x ∈ Subalgebra.center k H ↔ S x ∈ Subalgebra.center k H := by
  rw [Subalgebra.mem_center_iff,Subalgebra.mem_center_iff]
  constructor
  · intro h y
    obtain ⟨z,rfl⟩ := (finite_antipode_bijective k H).2 y
    rw [← antipode_mul_antidistrib,← antipode_mul_antidistrib,h]
  · intro h y
    apply (finite_antipode_bijective k H).1
    rw [antipode_mul_antidistrib,antipode_mul_antidistrib,h]

variable (k H) in
def centerAntipode : Subalgebra.center k H ≃ₗ[k] Subalgebra.center k H :=
  (antipodeEquiv k H).ofSubmodules (Subalgebra.center k H).toSubmodule
    (Subalgebra.center k H).toSubmodule (by
      ext x
      obtain ⟨y,rfl⟩ := (antipodeEquiv k H).surjective x
      simp only [Submodule.mem_map,LinearEquiv.coe_coe,EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right]
      exact central_iff y)

def centerEquiv : (Z).1.invariants ≃ₗ[k] Subalgebra.center k H :=
  (coordinates a).ofSubmodules _ (Subalgebra.center k H).toSubmodule (by
    ext x
    obtain ⟨z,rfl⟩ := (coordinates a).surjective x
    simp only [Submodule.mem_map,LinearEquiv.coe_coe,EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right]
    change (∀ h : H, (Z).1.ρ h z = counit (R := k) h • z) ↔
      coordinates a z ∈ Subalgebra.center k H
    rw [← fixed_iff]
    apply forall_congr'
    intro h
    rw [← (coordinates a).injective.eq_iff,action,map_smul])

def degreeOne : (𝟙_ (C) ⟶ tensorPowerObject (A).obj 1) ≃ₗ[k] Subalgebra.center k H :=
  ((Linear.homCongr k (Iso.refl _) (ρ_ (A).obj)).trans (invariantEquiv _)).trans (centerEquiv a)

theorem degreeOne_apply (f : 𝟙_ (C) ⟶ tensorPowerObject (A).obj 1) :
    (degreeOne a f).val =
      coordinates a ((TensorProduct.rid k (A).obj.V) (f.hom.hom (1 : k))) := by
  change coordinates a ((𝟙 (𝟙_ (C)) ≫ f ≫ (ρ_ (A).obj).hom).hom.hom (1 : k)) = _
  rw [Category.id_comp]
  rfl

theorem degreeOne_step (f : 𝟙_ (C) ⟶ tensorPowerObject (A).obj 1) :
    (centerAntipode k H ^ (-2 : ℤ)) (degreeOne a f) =
      degreeOne a (PivotalPair.step k (A) 0 f) := by
  apply Subtype.ext
  rw [degreeOne_apply a (PivotalPair.step k (A) 0 f),← cyclic_step]
  let b := (bidualAutomorphism (A).lift).symm
  let e := TensorProduct.rid k (A).obj.V
  have aux (t : (A).obj.V ⊗[k] k) :
      e (cyclicMap (A) 0 t) = b (e t) := by
    induction t with
    | tmul x c =>
      change e ((c • b x) ⊗ₜ[k] (1 : k)) = b (c • x)
      simp [e]
    | add x y hx hy => simp only [map_add,hx,hy]
  rw [aux,pivotal_inverse,← degreeOne_apply]
  rw [zpow_neg,zpow_ofNat,pow_two,mul_inv_rev]
  rfl

/-- Shimizu, Proposition 7.3. -/
theorem trace_center (r : ℤ) :
    positive k (A) 0 r =
      LinearMap.trace k _ (centerAntipode k H ^ ((-2 : ℤ) * r)).toLinearMap := by
  rw [zpow_mul]
  exact trace_winding (degreeOne a) _ _ (degreeOne_step a) _

theorem centerAntipode_pow (n : ℕ) (x : Subalgebra.center k H) :
    ((centerAntipode k H ^ n) x).val = (S ^ n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,← ih]
    rfl

/-- An inner even antipode power gives an indicator period without a choice of pivot. -/
theorem periodic {m : ℕ} (u : Hˣ)
    (h : ∀ x : H, (S ^ (2*m)) x = u.val * x * u.inv) :
    Function.Periodic (positive k (A) 0) (m : ℤ) := by
  have h₀ : centerAntipode k H ^ (2*m) = 1 := by
    ext x
    rw [centerAntipode_pow,h,(Subalgebra.mem_center_iff.mp x.property),mul_assoc,
      Units.val_inv,mul_one]
    rfl
  intro r
  rw [trace_center,trace_center,mul_add,zpow_add,show (-2 : ℤ) * m = -((2*m : ℕ) : ℤ) by simp,
    zpow_neg,zpow_natCast,h₀,inv_one,mul_one]

end CatLib.HopfIndicator.Adjoint
