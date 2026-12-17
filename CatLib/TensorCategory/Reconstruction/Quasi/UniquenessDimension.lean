/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:30:01 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BasicFiberUniqueness
public import CatLib.TensorCategory.FiberFunctor
public import CatLib.TensorCategory.GrothendieckDimension
public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Dimensions of a quasi-fiber functor (EGNO 5.12.8)

The dimensions of the fibers give a nonnegative character of the
Grothendieck ring. Its uniqueness uses EGNO 4.5.4 and 3.3.6(3), with
only EGNO left duals. Exact functors with these dimensions on simples
are naturally isomorphic by projective corepresentability.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiFiberStructure
open CategoryTheory MonoidalCategory GrothendieckRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] {F G : C ⥤ ModuleCat.{w} k}
    (J : QuasiFiberStructure k F) (K : QuasiFiberStructure k G)

include J in
theorem finrank_shortExact (S : ShortComplex C) (hs : S.ShortExact) :
    Module.finrank k (F.obj S.X₂) =
      Module.finrank k (F.obj S.X₁) + Module.finrank k (F.obj S.X₃) := by
  let := J.base.preservesFiniteLimits
  let := J.base.preservesFiniteColimits
  let := F.additive_of_preserves_binary_products
  let : Module.Finite k (S.map F).X₁ := J.base.finite S.X₁
  let : Module.Finite k (S.map F).X₃ := J.base.finite S.X₃
  exact ModuleCat.free_shortExact_finrank_add (hs.map_of_exact F) rfl rfl

include J in
theorem finrank_tensor (X Y : C) : Module.finrank k (F.obj (X ⊗ Y)) =
    Module.finrank k (F.obj X) * Module.finrank k (F.obj Y) := by
  let := J.base.finite
  have h : Module.finrank k (F.obj (X ⊗ Y)) =
      Module.finrank k (F.obj X ⊗[k] F.obj Y) :=
    (J.tensorIso.app (X, Y)).symm.toLinearEquiv.finrank_eq
  exact h.trans (Module.finrank_tensorProduct ..)

include J in
theorem finrank_unit : Module.finrank k (F.obj (𝟙_ C)) = 1 :=
  J.unitIso.symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

/-- Fiber dimension as a character. Coherence of the tensor comparison
is unnecessary, as only its components up to isomorphism enter. -/
def dimensionCharacter : GrothendieckRing C →+* ℂ :=
  GrothendieckRing.lift (fun X => (Module.finrank k (F.obj X) : ℂ))
    (fun e => congrArg Nat.cast (F.mapIso e).toLinearEquiv.finrank_eq)
    (fun S h => by rw [J.finrank_shortExact S h, Nat.cast_add])
    (fun X Y => by rw [J.finrank_tensor X Y, Nat.cast_mul])
    (by rw [J.finrank_unit, Nat.cast_one])

@[simp] theorem dimensionCharacter_of (X : C) :
    J.dimensionCharacter (of X) = (Module.finrank k (F.obj X) : ℂ) :=
  GrothendieckRing.lift_of ..

variable [MonoidalPreadditive C] [RingCategory k C] [RightRigidCategory C]

include J in
/-- The dimensions are intrinsic, even without enough projectives.
Only the set of simple classes must be finite for this statement. -/
theorem finrank_eq_fpDim [Fintype (SimpleClass C)] (X : C) :
    (Module.finrank k (F.obj X) : ℝ) = (compositionPositiveBasis k).fpDim (of X) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_natCast, ← J.dimensionCharacter_of]
  apply (compositionPositiveBasis k).eq_fpDim_of_nonnegative
    (compositionPositiveBasis_isUnital k) (compositionPositiveBasis_isTransitive k)
  intro i
  refine ⟨Module.finrank k (F.obj i.rep), Nat.cast_nonneg _, ?_⟩
  change J.dimensionCharacter (compositionBasis k i) = _
  rw [compositionBasis_apply, dimensionCharacter_of, Complex.ofReal_natCast]

include J K in
theorem finrank_eq [Finite (SimpleClass C)] (X : C) :
    Module.finrank k (F.obj X) = Module.finrank k (G.obj X) := by
  let := Fintype.ofFinite (SimpleClass C)
  exact_mod_cast (J.finrank_eq_fpDim X).trans (K.finrank_eq_fpDim X).symm

include J K in
/-- EGNO 5.12.8, underlying functors. Projective covers of simples determine
the corepresenting object, without assuming that the category is split. -/
theorem nonempty_iso [FiniteAbelianCategory k C] : Nonempty (F ≅ G) := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.preservesFiniteColimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  let := K.base.linear
  let := K.base.preservesFiniteLimits
  let := K.base.preservesFiniteColimits
  let := K.base.finite
  let := G.additive_of_preserves_binary_products
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  exact FiniteAbelianCategory.nonempty_iso_of_finrank_simple k F G (fun S _ => J.finrank_eq K S)

end CatLib.QuasiFiberStructure
