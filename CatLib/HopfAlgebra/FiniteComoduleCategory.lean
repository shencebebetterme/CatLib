/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:48:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Abelian.FiniteLength
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.Equiv.Opposite

/-! # Finite-dimensional rational modules over the dual algebra (EGNO 1.9.5)

An action is rational if every matrix coefficient is evaluation at an
element of the coalgebra, rather than an arbitrary element of the bidual.
The argument works for the dual algebra and its opposite. It proves closure
under subobjects, quotients and finite products inside the module category.
For a finite-dimensional coalgebra the rationality condition is automatic.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits
open scoped ModuleCat Classical ZeroObject
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type w} [Field k] {C : Type v} [AddCommGroup C] [Module k C]
    {A : Type u} [Ring A] [Algebra k A] (e : A ≃ₗ[k] Module.Dual k C)

/-- The finite-dimensional modules with all matrix coefficients represented
by elements of `C`, for the pairing between `A` and `C` given by `e`. -/
def finiteRational : ObjectProperty (ModuleCat.{u} A) := fun M =>
  FiniteDimensional k M ∧ ∀ (x : M) (φ : Module.Dual k M),
    ∃ c : C, ∀ a : A, φ (a • x) = e a c

namespace finiteRational
local notation "P" => finiteRational e

instance : (P).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ h := by
    let := h.1
    have inj : Function.Injective (f.hom.restrictScalars k) :=
      (ModuleCat.mono_iff_injective f).mp inferInstance
    refine ⟨FiniteDimensional.of_injective _ inj, fun x φ => ?_⟩
    obtain ⟨ψ, rfl⟩ := LinearMap.dualMap_surjective_of_injective inj φ
    obtain ⟨c, hc⟩ := h.2 (f.hom x) ψ
    refine ⟨c, fun a => ?_⟩
    change ψ (f.hom (a • x)) = _
    rw [map_smul, hc]

instance : (P).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h := by
    let := h.1
    have surj : Function.Surjective (f.hom.restrictScalars k) :=
      (ModuleCat.epi_iff_surjective f).mp inferInstance
    refine ⟨FiniteDimensional.of_surjective _ surj, fun y φ => ?_⟩
    obtain ⟨x, hx⟩ := surj y
    obtain ⟨c, hc⟩ := h.2 x (φ.comp (f.hom.restrictScalars k))
    refine ⟨c, fun a => ?_⟩
    change f.hom x = y at hx
    rw [← hx, ← map_smul]
    exact hc a

instance : (P).ContainsZero where
  exists_zero := by
    let Z := (0 : ModuleCat.{u} A)
    have : Subsingleton Z := ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    exact ⟨Z, isZero_zero _, inferInstance, fun x φ => ⟨0, fun a => by
      rw [Subsingleton.elim (a • x) 0, map_zero, map_zero]⟩⟩

/-- The projections of a product are jointly injective on underlying vectors. -/
private theorem joint_injective {J : Type} {M : ModuleCat.{u} A}
    (p : (P).LimitOfShape (Discrete J) M) :
    Function.Injective (fun x : M => fun j => (p.π.app j).hom x) := by
  intro x y h
  let f (z : M) : ModuleCat.of A A ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton A M z)
  have eq : f x = f y := by
    apply p.isLimit.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (p.π.app j).hom (a • x) = (p.π.app j).hom (a • y)
    rw [map_smul, map_smul]
    exact congrArg (a • ·) (congrFun h j)
  simpa [f] using congrArg (fun t => t.hom (1 : A)) eq

instance : (P).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro M ⟨p⟩
    let := Fintype.ofFinite (Discrete J)
    let V := fun i : Discrete J => ↥(p.diag.obj i)
    have (i : Discrete J) : FiniteDimensional k (V i) := (p.prop_diag_obj i).1
    let f : M →ₗ[k] (∀ j, V j) := LinearMap.pi fun j => (p.π.app j).hom.restrictScalars k
    have hf : Function.Injective f := joint_injective e p
    refine ⟨FiniteDimensional.of_injective f hf, fun x φ => ?_⟩
    obtain ⟨ψ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hf φ
    choose c hc using fun j => (p.prop_diag_obj j).2 ((p.π.app j).hom x)
      (ψ.comp (LinearMap.single k V j))
    refine ⟨∑ j, c j, fun a => ?_⟩
    change ψ (f (a • x)) = _
    rw [map_sum]
    simp_rw [← hc, LinearMap.comp_apply, ← map_sum]
    apply congrArg ψ
    rw [← LinearMap.sum_single_apply V (f (a • x))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (Pi.single j : V j → ∀ i, V i) (map_smul (p.π.app j).hom a x)⟩

instance finite (X : (P).FullSubcategory) : FiniteDimensional k X.obj := X.property.1

/-- Restriction of scalars sends intertwiners injectively into the linear maps. -/
def underlyingHom (X Y : (P).FullSubcategory) : (X ⟶ Y) →ₗ[k] (X.obj →ₗ[k] Y.obj) where
  toFun f := f.hom.hom.restrictScalars k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem underlyingHom_injective (X Y : (P).FullSubcategory) :
    Function.Injective (underlyingHom e X Y) := by
  intro f g h
  apply (P).ι.map_injective
  apply ModuleCat.hom_ext
  exact LinearMap.ext (fun x => LinearMap.congr_fun h x)

instance preservesFiniteLimits : PreservesFiniteLimits (P).ι := by
  have := (P).preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels _

instance preservesFiniteColimits : PreservesFiniteColimits (P).ι := by
  have := (P).preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- Short exact sequences of rational modules are exact on underlying
vectors, so their dimensions add. -/
theorem finrank_shortExact (S : ShortComplex (P).FullSubcategory) (h : S.ShortExact) :
    Module.finrank k S.X₂.obj = Module.finrank k S.X₁.obj + Module.finrank k S.X₃.obj := by
  have he := h.map_of_exact (P).ι
  let f := S.f.hom.hom.restrictScalars k
  let g := S.g.hom.hom.restrictScalars k
  have hi : Function.Injective f := he.moduleCat_injective_f
  have hs : Function.Surjective g := he.moduleCat_surjective_g
  have ex : LinearMap.ker g = LinearMap.range f := by
    ext x
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he.exact x
  have rank := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, ex, LinearMap.finrank_range_of_inj hi,
    add_comm] at rank
  exact rank.symm

instance locallyFinite : LocallyFinite k (P).FullSubcategory where
  hom_finite X Y := FiniteDimensional.of_injective _ (underlyingHom_injective e X Y)
  finite_length := HasFiniteLength.of_measure (fun X => Module.finrank k X.obj) (by
    intro X nz
    have : Nontrivial X.obj := by
      by_contra! h
      apply nz
      rw [IsZero.iff_id_eq_zero]
      apply underlyingHom_injective e
      exact LinearMap.ext (fun _ => Subsingleton.elim _ _)
    exact Module.finrank_pos) (finrank_shortExact e)

/-- If the pairing space is finite dimensional, reflexivity represents
every coefficient, so all finite-dimensional modules qualify. -/
theorem of_finite [FiniteDimensional k C] (M : ModuleCat.{u} A) [FiniteDimensional k M] :
    (P) M := by
  refine ⟨inferInstance, fun x φ => ?_⟩
  let t : A →ₗ[k] M := (LinearMap.toSpanSingleton A M x).restrictScalars k
  let ψ := φ.comp (t.comp e.symm.toLinearMap)
  refine ⟨(Module.evalEquiv k C).symm ψ, fun a => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply]
  simp [ψ, t]

/-- The regular module is a projective generator when the coalgebra is
finite dimensional. This also yields projective covers in the subcategory. -/
instance finiteAbelian [FiniteDimensional k C] : FiniteAbelianCategory k (P).FullSubcategory := by
  let R := ModuleCat.of A A
  have hR (M : ModuleCat.{u} A) (x : M) (h : ∀ y : M, ∃ a : A, a • x = y) : (P) M := by
    have : FiniteDimensional k A := FiniteDimensional.of_injective e.toLinearMap e.injective
    let t : A →ₗ[k] M := (LinearMap.toSpanSingleton A M x).restrictScalars k
    have : FiniteDimensional k M := FiniteDimensional.of_surjective t h
    exact of_finite e M
  let G : (P).FullSubcategory := ⟨R, hR R (1 : A) (fun y => ⟨y, mul_one (y : A)⟩)⟩
  have : Projective R := (IsProjective.iff_projective (R := A) A).mp inferInstance
  have : Projective G := by
    constructor
    intro X Y f g hg
    have : Epi g.hom := (P).ι.map_epi g
    exact ⟨(P).homMk (Projective.factorThru f.hom g.hom),
      (P).ι.map_injective (Projective.factorThru_comp f.hom g.hom)⟩
  apply FiniteAbelianCategory.ofProjectiveSeparator k G
  rw [Preadditive.isSeparator_iff]
  intro X Y f hf
  apply (P).ι.map_injective
  apply ModuleCat.hom_ext
  ext x
  let g : G ⟶ X := (P).homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton A X.obj x))
  have h := congrArg (fun a : G ⟶ Y => a.hom.hom (1 : A)) (hf g)
  change f.hom.hom ((1 : A) • x) = 0 at h
  rw [one_smul] at h
  exact h

end finiteRational

/-- Finite-dimensional right comodules, as rational left modules over the
convolution algebra. -/
abbrev FiniteRightComodule (k : Type w) [Field k] (C : Type v)
    [AddCommGroup C] [Module k C] [Coalgebra k C] :=
  (finiteRational (WithConv.linearEquiv k (C →ₗ[k] k))).FullSubcategory

/-- Finite-dimensional left comodules, as rational right modules over the
convolution algebra. -/
abbrev FiniteLeftComodule (k : Type w) [Field k] (C : Type v)
    [AddCommGroup C] [Module k C] [Coalgebra k C] :=
  (finiteRational ((MulOpposite.opLinearEquiv k).symm.trans
    (WithConv.linearEquiv k (C →ₗ[k] k)))).FullSubcategory

end CatLib
