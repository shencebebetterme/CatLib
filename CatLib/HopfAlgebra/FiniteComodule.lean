/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:55:10 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteComoduleCategory
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Recovering the tensor coaction of a rational module

A finite-dimensional module over the dual algebra is rational exactly when
its action is obtained by evaluating the coalgebra factor of a tensor. We
recover that tensor, prove the coaction laws, and identify its intertwiners.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory TensorProduct WithConv
open scoped ModuleCat Classical
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type w} [Field k] {C : Type v} [AddCommGroup C] [Module k C]
    {A : Type u} [Ring A] [Algebra k A] (e : A ≃ₗ[k] Module.Dual k C)

namespace finiteRational

section Tensor
variable (V : Type*) [AddCommGroup V] [Module k V]

/-- Evaluate the right factor of a tensor at a linear functional. -/
def contract (f : C →ₗ[k] k) : V ⊗[k] C →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ f.lTensor V

@[simp] theorem contract_tmul (f : C →ₗ[k] k) (x : V) (c : C) :
    contract V f (x ⊗ₜ[k] c) = f c • x := by simp [contract]

variable {V}

/-- Linear functionals on the coalgebra separate the tensors. -/
theorem contract_ext {x y : V ⊗[k] C}
    (h : ∀ f : C →ₗ[k] k, contract V f x = contract V f y) : x = y := by
  let b := Module.Basis.ofVectorSpace k C
  apply (TensorProduct.equivFinsuppOfBasisRight (M := V) b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply,
    TensorProduct.equivFinsuppOfBasisRight_apply]
  exact h (b.coord i)

theorem contract_rTensor {W : Type*} [AddCommGroup W] [Module k W]
    (f : C →ₗ[k] k) (l : V →ₗ[k] W) (z : V ⊗[k] C) :
    contract W f (l.rTensor C z) = l (contract V f z) := by
  induction z <;> simp_all

/-- A tensor always has representable matrix coefficients. -/
theorem exists_coefficient (φ : Module.Dual k V) (z : V ⊗[k] C) :
    ∃ c : C, ∀ f : Module.Dual k C, φ (contract V f z) = f c := by
  induction z with
  | tmul x c => exact ⟨φ x • c, fun f => by simp [mul_comm]⟩
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, fun f => by simp [hc, hd]⟩

end Tensor

variable (X Y : (finiteRational e).FullSubcategory)

theorem exists_tensor (x : X.obj) :
    ∃ z : X.obj ⊗[k] C, ∀ a : A, contract X.obj (e a) z = a • x := by
  let b := Module.finBasis k X.obj
  choose c hc using fun i => X.property.2 x (b.coord i)
  refine ⟨∑ i, b i ⊗ₜ[k] c i, fun a => ?_⟩
  rw [map_sum]
  simp_rw [contract_tmul, ← hc]
  exact b.sum_repr _

/-- Recover the unique tensor whose evaluations are the given action. -/
def coact : X.obj →ₗ[k] X.obj ⊗[k] C where
  toFun x := (exists_tensor e X x).choose
  map_add' x y := by
    apply contract_ext
    intro f
    obtain ⟨a, rfl⟩ := e.surjective f
    rw [map_add, (exists_tensor e X _).choose_spec a, (exists_tensor e X _).choose_spec a,
      (exists_tensor e X _).choose_spec a, smul_add]
  map_smul' t x := by
    apply contract_ext
    intro f
    obtain ⟨a, rfl⟩ := e.surjective f
    rw [map_smul, (exists_tensor e X _).choose_spec a, (exists_tensor e X _).choose_spec a]
    exact smul_comm a t x

theorem contract_coact (a : A) (x : X.obj) :
    contract X.obj (e a) (coact e X x) = a • x := (exists_tensor e X x).choose_spec a

/-- The matrix-coefficient criterion is equivalent to existence of tensor values. -/
theorem iff_coact (M : ModuleCat.{u} A) [FiniteDimensional k M] :
    finiteRational e M ↔ ∃ ρ : M →ₗ[k] M ⊗[k] C, ∀ (a : A) (x : M),
      contract M (e a) (ρ x) = a • x := by
  constructor
  · intro h
    exact ⟨coact e ⟨M, h⟩, contract_coact e ⟨M, h⟩⟩
  · rintro ⟨ρ, h⟩
    refine ⟨inferInstance, fun x φ => ?_⟩
    obtain ⟨c, hc⟩ := exists_coefficient φ (ρ x)
    exact ⟨c, fun a => by rw [← h]; exact hc _⟩

/-- The intertwiners are precisely the linear maps compatible with coaction. -/
theorem intertwiner_iff (l : X.obj →ₗ[k] Y.obj) :
    (∀ (a : A) (x : X.obj), l (a • x) = a • l x) ↔
    ∀ x, l.rTensor C (coact e X x) = coact e Y (l x) := by
  constructor
  · intro h x
    apply contract_ext
    intro f
    obtain ⟨a, rfl⟩ := e.surjective f
    rw [contract_rTensor, contract_coact, contract_coact, h]
  · intro h a x
    rw [← contract_coact e X, ← contract_rTensor, h, contract_coact]

end finiteRational

section Coaction
open finiteRational
variable {V : Type*} [AddCommGroup V] [Module k V]

private theorem pair_contract (f g : C →ₗ[k] k) (v : V) (z : C ⊗[k] C) :
    contract V f (contract (V ⊗[k] C) g
      ((TensorProduct.assoc k V C C).symm (v ⊗ₜ[k] z))) =
      LinearMap.mul' k k (TensorProduct.map f g z) • v := by
  induction z with
  | tmul c d =>
    simp only [TensorProduct.assoc_symm_tmul, contract_tmul, map_smul,
      TensorProduct.map_tmul, LinearMap.mul'_apply, mul_smul]
    exact smul_comm _ _ _
  | add x y hx hy => simp [tmul_add, hx, hy, add_smul]

variable [Coalgebra k C]

theorem convolution_contract (f g : C →ₗ[k] k) (z : V ⊗[k] C) :
    contract V f (contract (V ⊗[k] C) g
      ((TensorProduct.assoc k V C C).symm ((Coalgebra.comul (R := k)).lTensor V z))) =
      contract V (toConv f * toConv g).ofConv z := by
  induction z with
  | tmul v c =>
    rw [LinearMap.lTensor_tmul, pair_contract, contract_tmul]
    rfl
  | add x y hx hy => simp [hx, hy]

local notation "E" => WithConv.linearEquiv k (C →ₗ[k] k)

/-- The right coaction of an object of the rational module category. -/
def FiniteRightComodule.coaction (X : FiniteRightComodule k C) : RightCoaction k C X.obj where
  coact := coact E X
  coassoc := by
    apply LinearMap.ext
    intro x
    apply (TensorProduct.assoc k X.obj C C).symm.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    apply contract_ext
    intro g
    apply contract_ext
    intro f
    rw [contract_rTensor, convolution_contract]
    change contract X.obj (E (toConv f)) (coact E X
      (contract X.obj (E (toConv g)) (coact E X x))) =
        contract X.obj (E (toConv f * toConv g)) (coact E X x)
    rw [contract_coact, contract_coact, contract_coact, mul_smul]
  counit := by
    apply LinearMap.ext
    intro x
    apply (TensorProduct.rid k X.obj).injective
    change contract X.obj (E 1) (coact E X x) = TensorProduct.rid k X.obj (x ⊗ₜ[k] (1 : k))
    rw [contract_coact, one_smul]
    simp

end Coaction

/-- Left-handed version of `RightCoaction`, with the coalgebra factor first. -/
structure LeftCoaction (k : Type*) [Field k] (C V : Type*) [AddCommGroup C] [Module k C]
    [Coalgebra k C] [AddCommGroup V] [Module k V] where
  coact : V →ₗ[k] C ⊗[k] V
  coassoc : coact.lTensor C ∘ₗ coact =
    (TensorProduct.assoc k C C V).toLinearMap ∘ₗ (Coalgebra.comul (R := k)).rTensor V ∘ₗ coact
  counit : (Coalgebra.counit (R := k)).rTensor V ∘ₗ coact = TensorProduct.mk k k V 1

section Left
open finiteRational
variable {V : Type*} [AddCommGroup V] [Module k V]

def contractLeft (V : Type*) [AddCommGroup V] [Module k V] (f : C →ₗ[k] k) :
    C ⊗[k] V →ₗ[k] V :=
  contract V f ∘ₗ (TensorProduct.comm k C V).toLinearMap

@[simp] theorem contractLeft_tmul (f : C →ₗ[k] k) (x : V) (c : C) :
    contractLeft V f (c ⊗ₜ[k] x) = f c • x := by simp [contractLeft]

theorem contractLeft_ext {x y : C ⊗[k] V}
    (h : ∀ f : C →ₗ[k] k, contractLeft V f x = contractLeft V f y) : x = y :=
  (TensorProduct.comm k C V).injective (contract_ext h)

theorem contractLeft_lTensor {W : Type*} [AddCommGroup W] [Module k W]
    (f : C →ₗ[k] k) (l : V →ₗ[k] W) (z : C ⊗[k] V) :
    contractLeft W f (l.lTensor C z) = l (contractLeft V f z) := by
  induction z <;> simp_all

private theorem pair_contractLeft (f g : C →ₗ[k] k) (v : V) (z : C ⊗[k] C) :
    contractLeft V g (contractLeft (C ⊗[k] V) f
      ((TensorProduct.assoc k C C V) (z ⊗ₜ[k] v))) =
      LinearMap.mul' k k (TensorProduct.map f g z) • v := by
  induction z with
  | tmul c d => simp [mul_smul]
  | add x y hx hy => simp [add_tmul, hx, hy, add_smul]

variable [Coalgebra k C]

theorem convolution_contractLeft (f g : C →ₗ[k] k) (z : C ⊗[k] V) :
    contractLeft V g (contractLeft (C ⊗[k] V) f
      ((TensorProduct.assoc k C C V) ((Coalgebra.comul (R := k)).rTensor V z))) =
      contractLeft V (toConv f * toConv g).ofConv z := by
  induction z with
  | tmul c v =>
    rw [LinearMap.rTensor_tmul, pair_contractLeft, contractLeft_tmul]
    rfl
  | add x y hx hy => simp [hx, hy]

/-- Swap the two factors to express the coaction in the left convention. -/
def finiteRational.coactLeft (X : (finiteRational e).FullSubcategory) :
    X.obj →ₗ[k] C ⊗[k] X.obj :=
  (TensorProduct.comm k X.obj C).toLinearMap ∘ₗ finiteRational.coact e X

omit [Coalgebra k C] in
theorem finiteRational.contract_coactLeft (X : (finiteRational e).FullSubcategory)
    (a : A) (x : X.obj) :
    contractLeft X.obj (e a) (coactLeft e X x) = a • x := by
  simpa [contractLeft, coactLeft] using contract_coact e X a x

theorem FiniteLeftComodule.contract_coact (X : FiniteLeftComodule k C)
    (f : WithConv (C →ₗ[k] k)) (x : X.obj) :
    contractLeft X.obj f.ofConv (coactLeft _ X x) = MulOpposite.op f • x :=
  finiteRational.contract_coactLeft _ X (MulOpposite.op f) x

/-- A rational right module is a left comodule. -/
def FiniteLeftComodule.coaction (X : FiniteLeftComodule k C) : LeftCoaction k C X.obj where
  coact := coactLeft _ X
  coassoc := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    apply contractLeft_ext
    intro f
    apply contractLeft_ext
    intro g
    rw [contractLeft_lTensor, convolution_contractLeft]
    rw [FiniteLeftComodule.contract_coact X (toConv f),
      FiniteLeftComodule.contract_coact X (toConv g), FiniteLeftComodule.contract_coact,
      MulOpposite.op_mul, mul_smul]
  counit := by
    apply LinearMap.ext
    intro x
    apply (TensorProduct.lid k X.obj).injective
    have h : ∀ z : C ⊗[k] X.obj, TensorProduct.lid k X.obj
        ((Coalgebra.counit (R := k)).rTensor X.obj z) =
        contractLeft X.obj (1 : WithConv (C →ₗ[k] k)).ofConv z := by
      intro z
      induction z <;> simp_all [LinearMap.convOne_def]
    rw [LinearMap.comp_apply, h, FiniteLeftComodule.contract_coact]
    simp

end Left

namespace finiteRational

variable {V : Type u} [AddCommGroup V] [Module k V]

theorem contract_add (f g : C →ₗ[k] k) (z : V ⊗[k] C) :
    contract V (f + g) z = contract V f z + contract V g z := by
  induction z <;> simp_all [add_smul, add_add_add_comm]

theorem contract_smul (t : k) (f : C →ₗ[k] k) (z : V ⊗[k] C) :
    contract V (t • f) z = t • contract V f z := by
  induction z <;> simp_all [mul_smul, smul_add]

/-- An additive presentation of a module by vectors intertwining the
actions on the nose is enough to verify rationality. -/
theorem of_intertwining [FiniteDimensional k V] (ρ : V →ₗ[k] V ⊗[k] C)
    (h₁ : ∀ x, contract V (e 1) (ρ x) = x) (M : ModuleCat.{u} A)
    (s : V ≃+ M) (h : ∀ (a : A) x, s (contract V (e a) (ρ x)) = a • s x) :
    finiteRational e M := by
  let t : V →ₗ[k] M :=
    { toFun := s
      map_add' := s.map_add
      map_smul' r x := by
        rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul A r (s x), ← h,
          Algebra.algebraMap_eq_smul_one, map_smul e, contract_smul, h₁] }
  have ht : Function.Surjective t := s.surjective
  refine ⟨FiniteDimensional.of_surjective t ht, fun x φ => ?_⟩
  obtain ⟨y, rfl⟩ := s.surjective x
  obtain ⟨c, hc⟩ := exists_coefficient (φ.comp t) (ρ y)
  exact ⟨c, fun a => by rw [← h]; exact hc (e a)⟩

/-- Package the action given by evaluating one tensor factor. The two
hypotheses express the coaction laws after applying linear functionals. -/
def ofTensor [FiniteDimensional k V] (ρ : V →ₗ[k] V ⊗[k] C)
    (h₁ : ∀ x, contract V (e 1) (ρ x) = x)
    (h₂ : ∀ (a b : A) x, contract V (e (a * b)) (ρ x) =
      contract V (e a) (ρ (contract V (e b) (ρ x)))) : (finiteRational e).FullSubcategory := by
  letI act : Module A V :=
    { smul := fun a x => contract V (e a) (ρ x)
      one_smul := h₁
      mul_smul := h₂
      smul_add := fun a x y => map_add ((contract V (e a)).comp ρ) x y
      smul_zero := fun a => map_zero ((contract V (e a)).comp ρ)
      add_smul := fun a b x => by
        change contract V (e (a + b)) (ρ x) = _
        rw [map_add, contract_add]
        rfl
      zero_smul := fun x => by
        change contract V (e 0) (ρ x) = 0
        rw [map_zero]
        generalize ρ x = z
        induction z <;> simp_all }
  exact ⟨ModuleCat.of A V, of_intertwining e ρ h₁ (ModuleCat.of A V)
    (AddEquiv.refl V) (fun _ _ => rfl)⟩

end finiteRational

section FromCoaction
open finiteRational
variable [Coalgebra k C] {V : Type (max v w)} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]

/-- Every finite-dimensional right coaction yields an object of the category. -/
def RightCoaction.toFiniteRightComodule (ρ : RightCoaction k C V) :
    FiniteRightComodule k C := by
  refine ofTensor (WithConv.linearEquiv k (C →ₗ[k] k)) ρ.coact ?_ ?_
  · intro x
    have h := LinearMap.congr_fun ρ.counit x
    change TensorProduct.rid k V ((Coalgebra.counit (R := k)).lTensor V (ρ.coact x)) = x
    rw [show (Coalgebra.counit (R := k)).lTensor V (ρ.coact x) = x ⊗ₜ[k] (1 : k) from h]
    simp
  · intro a b x
    have h := LinearMap.congr_fun ρ.coassoc x
    change TensorProduct.assoc k V C C (ρ.coact.rTensor C (ρ.coact x)) =
      (Coalgebra.comul (R := k)).lTensor V (ρ.coact x) at h
    change contract V (toConv a.ofConv * toConv b.ofConv).ofConv (ρ.coact x) = _
    rw [← convolution_contract, ← h, LinearEquiv.symm_apply_apply, contract_rTensor]
    rfl

/-- Every finite-dimensional left coaction yields an object of the category. -/
def LeftCoaction.toFiniteLeftComodule (ρ : LeftCoaction k C V) :
    FiniteLeftComodule k C := by
  refine ofTensor ((MulOpposite.opLinearEquiv (M := WithConv (C →ₗ[k] k)) k).symm.trans
    (WithConv.linearEquiv k (C →ₗ[k] k)))
    ((TensorProduct.comm k C V).toLinearMap ∘ₗ ρ.coact) ?_ ?_
  · intro x
    have h := LinearMap.congr_fun ρ.counit x
    have aux (z : C ⊗[k] V) : contractLeft V (Coalgebra.counit (R := k)) z =
        TensorProduct.lid k V ((Coalgebra.counit (R := k)).rTensor V z) := by
      induction z <;> simp_all
    change contractLeft V (Coalgebra.counit (R := k)) (ρ.coact x) = x
    rw [aux, show (Coalgebra.counit (R := k)).rTensor V (ρ.coact x) = (1 : k) ⊗ₜ[k] x from h]
    simp
  · intro a b x
    have h := LinearMap.congr_fun ρ.coassoc x
    change ρ.coact.lTensor C (ρ.coact x) = TensorProduct.assoc k C C V
      ((Coalgebra.comul (R := k)).rTensor V (ρ.coact x)) at h
    change contractLeft V (toConv b.unop.ofConv * toConv a.unop.ofConv).ofConv (ρ.coact x) = _
    rw [← convolution_contractLeft, ← h, contractLeft_lTensor]
    rfl

end FromCoaction

end CatLib
