/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:18:06 +08:00
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Tensoring a left module with a fixed right module (EGNO 1.6.3)

For any ring A, form the abelian group M ⊗[A] V by imposing the balancing
relations on the integral tensor product. The tensor–Hom adjunction proves
right exactness without finiteness or flatness assumptions on M.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModuleTensor
open CategoryTheory Limits
open scoped TensorProduct

universe u v

variable (A : Type v) [Ring A] (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M]

/-- The subgroup forcing the right action on M to agree with the left action on V. -/
def relations (V : ModuleCat.{u} A) : Submodule ℤ (M ⊗[ℤ] V) :=
  Submodule.span ℤ {z | ∃ (m : M) (a : A) (v : V),
    z = (MulOpposite.op a • m) ⊗ₜ[ℤ] v - m ⊗ₜ[ℤ] (a • v)}

/-- The abelian group of balanced tensors. -/
abbrev obj (V : ModuleCat.{u} A) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of ((M ⊗[ℤ] V) ⧸ relations A M V)

/-- A pure tensor in the balanced quotient. -/
def tmul (V : ModuleCat.{u} A) (m : M) (v : V) : obj A M V :=
  (relations A M V).mkQ (m ⊗ₜ[ℤ] v)

theorem balance (V : ModuleCat.{u} A) (m : M) (a : A) (v : V) :
    tmul A M V (MulOpposite.op a • m) v = tmul A M V m (a • v) := by
  apply (Submodule.Quotient.eq (relations A M V)).mpr
  exact Submodule.subset_span ⟨m, a, v, rfl⟩

@[simp] theorem add_tmul (V : ModuleCat.{u} A) (m n : M) (v : V) :
    tmul A M V (m + n) v = tmul A M V m v + tmul A M V n v := by
  simp [tmul, TensorProduct.add_tmul]

@[simp] theorem tmul_add (V : ModuleCat.{u} A) (m : M) (v w : V) :
    tmul A M V m (v + w) = tmul A M V m v + tmul A M V m w := by
  simp [tmul, TensorProduct.tmul_add]

/-- Two maps out of the quotient agree as soon as they agree on pure tensors. -/
theorem hom_ext {V : ModuleCat.{u} A} {N : AddCommGrpCat.{u}} {f g : obj A M V ⟶ N}
    (h : ∀ m v, f (tmul A M V m v) = g (tmul A M V m v)) : f = g := by
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨x, rfl⟩ := (relations A M V).mkQ_surjective z
  induction x using TensorProduct.inductionOn with
  | tmul m v => exact h m v
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The two reversals in the right action and precomposition cancel. -/
def precomp : A →+* DomMulAct Aᵐᵒᵖ where
  toFun a := DomMulAct.mk (MulOpposite.op a)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The module structure used in the target of currying. -/
@[instance_reducible] def homModule (N : AddCommGrpCat.{u}) : Module A (M →+ N) :=
  Module.compHom (M →+ N) (precomp A)

attribute [local instance] homModule

/-- The left A-module of additive maps M → N has action (a • f)(m) = f(m a). -/
abbrev homObj (N : AddCommGrpCat.{u}) : ModuleCat.{u} A :=
  ModuleCat.of A (M →+ N)

/-- Postcomposition on additive maps with the precomposition action. -/
def homFunctor : AddCommGrpCat.{u} ⥤ ModuleCat.{u} A where
  obj := homObj A M
  map f := ModuleCat.ofHom {
    toFun := fun h => f.hom.comp h
    map_add' := by intros; exact AddMonoidHom.ext fun _ => map_add f.hom _ _
    map_smul' := by intros; rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

variable {V : ModuleCat.{u} A} {N : AddCommGrpCat.{u}}

/-- Currying converts the balancing equation into A-linearity. -/
def curry (f : obj A M V ⟶ N) : V ⟶ homObj A M N :=
  ModuleCat.ofHom {
    toFun v := {
      toFun m := f (tmul A M V m v)
      map_zero' := by simp [tmul]
      map_add' := fun m n => by simp [tmul, TensorProduct.add_tmul] }
    map_add' := fun v w => AddMonoidHom.ext fun m => by simp [tmul, TensorProduct.tmul_add]
    map_smul' := fun a v => AddMonoidHom.ext fun m => congrArg f (balance A M V m a v).symm }

/-- An A-linear family of maps out of M is balanced, hence descends to the quotient. -/
def uncurry (f : V ⟶ homObj A M N) : obj A M V ⟶ N := by
  let b : M →+ V →+ N := (show V →+ M →+ N from f.hom.toAddMonoidHom).flip
  let L : M ⊗[ℤ] V →ₗ[ℤ] N := (TensorProduct.liftAddHom b (fun a m v => by
    rw [map_zsmul, AddMonoidHom.smul_apply, map_zsmul])).toIntLinearMap
  refine AddCommGrpCat.ofHom ((relations A M V).liftQ L ?_).toAddMonoidHom
  apply Submodule.span_le.mpr
  rintro _ ⟨m,a,v,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact (congrArg (fun h : M →+ N => h m) (map_smul f.hom a v)).symm

@[simp] theorem uncurry_tmul (f : V ⟶ homObj A M N) (m : M) (v : V) :
    uncurry A M f (tmul A M V m v) = (show M →+ N from f v) m := rfl

/-- The balanced universal property, in the uncurried formulation. -/
theorem existsUnique_lift (b : M →+ V →+ N)
    (hb : ∀ (m : M) (a : A) (v : V), b (MulOpposite.op a • m) v = b m (a • v)) :
    ∃! f : obj A M V ⟶ N, ∀ m v, f (tmul A M V m v) = b m v := by
  let t : V ⟶ homObj A M N := ModuleCat.ofHom {
    toFun := b.flip
    map_add' := map_add b.flip
    map_smul' := fun a v => AddMonoidHom.ext (fun m => (hb m a v).symm) }
  exact ⟨uncurry A M t, fun _ _ => rfl, fun _ h => hom_ext A M h⟩

/-- Tensor–Hom correspondence for a right and a left module over an arbitrary ring. -/
def homEquiv (V : ModuleCat.{u} A) (N : AddCommGrpCat.{u}) :
    (obj A M V ⟶ N) ≃ (V ⟶ (homFunctor A M).obj N) where
  toFun := curry A M
  invFun := uncurry A M
  left_inv _ := hom_ext A M fun _ _ => rfl
  right_inv _ := by ext; rfl

theorem homEquiv_naturality (V : ModuleCat.{u} A) (N P : AddCommGrpCat.{u})
    (g : N ⟶ P) (f : obj A M V ⟶ N) :
    homEquiv A M V P (f ≫ g) = homEquiv A M V N f ≫ (homFunctor A M).map g := by
  ext
  rfl

/-- Tensoring on the left with the fixed right A-module M. -/
def tensorFunctor : ModuleCat.{u} A ⥤ AddCommGrpCat.{u} :=
  Adjunction.leftAdjointOfEquiv (homEquiv A M) (homEquiv_naturality A M)

/-- The map associated to a left module homomorphism acts on the second variable. -/
@[simp] theorem map_tmul {W : ModuleCat.{u} A} (f : V ⟶ W) (m : M) (v : V) :
    (tensorFunctor A M).map f (tmul A M V m v) = tmul A M W m (f v) := rfl

/-- Tensor–Hom adjunction for arbitrary modules. -/
def adjunction : tensorFunctor A M ⊣ homFunctor A M :=
  Adjunction.adjunctionOfEquivLeft (homEquiv A M) (homEquiv_naturality A M)

instance isLeftAdjoint : (tensorFunctor A M).IsLeftAdjoint := (adjunction A M).isLeftAdjoint

/-- EGNO 1.6.3 in finite-colimit form. In fact the functor preserves all colimits. -/
theorem rightExact : PreservesFiniteColimits (tensorFunctor A M) := by infer_instance


instance additive : (tensorFunctor A M).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (rightExact A M)

/-- In the form of Definition 1.6.1, tensoring a short exact sequence
0 → X → Y → Z → 0 gives an exact sequence M ⊗ X → M ⊗ Y → M ⊗ Z → 0. -/
theorem map_shortExact (S : ShortComplex (ModuleCat.{u} A)) (h : S.ShortExact) :
    (S.map (tensorFunctor A M)).Exact ∧ Epi ((tensorFunctor A M).map S.g) := by
  have := h.epi_g
  exact ⟨h.exact.map_of_epi_of_preservesCokernel _ h.epi_g inferInstance,
    (tensorFunctor A M).map_epi S.g⟩

end CatLib.RightModuleTensor
