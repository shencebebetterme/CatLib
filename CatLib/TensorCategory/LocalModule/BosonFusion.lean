/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.Bimodule.FreeRetract
public import CatLib.TensorCategory.Bimodule.Regular
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.CategoryTheory.Semisimple.Abelian.Indecomposable
public import CatLib.TensorCategory.ExactPairingRetract
public import CatLib.TensorCategory.LocalModule.Biproducts
public import CatLib.TensorCategory.LocalModule.FreeFunctor
public import CatLib.TensorCategory.LocalModule.MonoidalLinear
public import CatLib.TensorCategory.Condensable
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
open CatLib
/-!
# Local modules over a condensable algebra form a fusion category

Let `A` be a condensable algebra (commutative, separable, connected) of a braided fusion category
`C` over a field `k`, and suppose that the underlying object of every local `A`-module
centralizes `A`.  (This holds for `A = 𝟙 ⊕ X` with `X` invertible: the action of `X` on a local
module is invertible, so locality says that the double braiding with `X` is the identity.)  Then
the braided monoidal category `LocalModules A` of local `A`-modules is a fusion category over `k`:

* it has finite biproducts and split idempotents, computed on the underlying objects
  (`CatLib.LocalModules.hasFiniteBiproducts`, `CatLib.LocalModules.isIdempotentComplete`);
* `A` is separable, so every module map is von Neumann regular, by averaging
  (`CatLib.LocalModules.exists_comp_comp_eq`);
* its spaces of morphisms are finite dimensional (`CatLib.LocalModules.finite_hom`);
* a local module `N` is a retract of the free module on its underlying object
  (`CatLib.LocalModules.exists_retract_free`); the free module functor on the centralizer of `A`
  is monoidal and the centralizer is rigid, so `N` has duals
  (`CatLib.LocalModules.nonempty_rigidCategory`);
* the free modules on the simple objects of `C` that centralize `A` map non-trivially to every
  non-zero local module (`CatLib.LocalModules.exists_generators`);
* `A` is connected, so the endomorphisms of the unit local module `A` are the scalars
  (`CatLib.LocalModules.bijective_algebraMap_end_unit`).

These are the hypotheses of `SemisimpleAbelian.isFusion_of_regular`.

## Main result

* `CatLib.LocalModules.isFusion_of_centralize`, `CatLib.LocalModules.isFusion_of_isCondensable`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace CatLib.LocalModules
set_option backward.isDefEq.respectTransparency false
open CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

section Regular

variable [IsCommMonObj A]

/-- Averaging over a separability idempotent: if every morphism of the ambient category is
von Neumann regular, so is every morphism of local modules over a separable commutative
algebra. -/
theorem exists_comp_comp_eq (hA : IsSeparableAlgebra A)
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) {M N : LocalModules A}
    (f : M ⟶ N) : ∃ g : N ⟶ M, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := Bimod.exists_comp_comp_eq (A := Mon.mk A) (B := Mon.mk A) hA hA hreg
    ((RightModules.toBraidedBimod (Mon.mk A)).map f.hom)
  exact ⟨homMk g.hom g.right_act_hom, hom_ext (congrArg Bimod.Hom.hom hg)⟩

/-- A local module over a separable commutative algebra whose underlying object centralizes
the algebra is a retract of the free module on its underlying object: the action map
`N ⊗ A ⟶ N` has a section that is a module map. -/
theorem exists_retract_free (hA : IsSeparableAlgebra A) (N : LocalModules A)
    (h : Centralizes N.obj.A A) :
    ∃ (i : N ⟶ free A N.obj.A h) (r : free A N.obj.A h ⟶ N), i ≫ r = 𝟙 N := by
  obtain ⟨i, h1, h2⟩ := Bimod.exists_section_actRight (A := Mon.mk A) (B := Mon.mk A) hA
    (RightModules.braidedBimodule (Mon.mk A) N.obj)
  refine ⟨homMk i h2, freeDesc h N (𝟙 N.obj.A), hom_ext ?_⟩
  rw [comp_val, freeDesc_val]
  change i ≫ 𝟙 N.obj.A ▷ A ≫ N.obj.a = 𝟙 N.obj.A
  erw [id_whiskerRight, Category.id_comp]
  exact h1

end Regular

section Linear

variable (k : Type w) [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- Spaces of maps of local modules are finite dimensional when those of the underlying
objects are. -/
theorem finite_hom (M N : LocalModules A) [Module.Finite k (M.obj.A ⟶ N.obj.A)] : Module.Finite k (M ⟶ N) :=
  Module.Finite.of_injective
    ({ toFun := fun f => f.hom.f
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (M ⟶ N) →ₗ[k] (M.obj.A ⟶ N.obj.A))
    fun _ _ h => hom_ext h

end Linear

section Unit

omit [BraidedCategory C] in
/-- A morphism `f` from an algebra `A` to an object with a right action `a` of `A` that
intertwines the multiplication of `A` with `a` is the action on the element `η ≫ f`. -/
theorem eq_one_comp_whiskerRight {N : C} (a : N ⊗ A ⟶ N) {f : A ⟶ N}
    (hf : μ[A] ≫ f = f ▷ A ≫ a) : f = (λ_ A).inv ≫ (η[A] ≫ f) ▷ A ≫ a := by
  rw [comp_whiskerRight, Category.assoc, ← hf, ← Category.assoc (η[A] ▷ A), MonObj.one_mul,
    Iso.inv_hom_id_assoc]

variable [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable (k : Type w) [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- The endomorphisms of the unit local module over a connected algebra (the morphisms from the
unit object to `A` form a line) are the scalars. -/
theorem bijective_algebraMap_end_unit (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    Function.Bijective (algebraMap k (End (𝟙_ (LocalModules A)))) := by
  -- the unit of `A` is not zero: otherwise every morphism from the unit object to `A` is zero
  have hη : η[A] ≠ 0 := by
    intro h0
    have h1 : 𝟙 A = 0 := by
      rw [← (ρ_ A).inv_hom_id, ← MonObj.mul_one, h0, MonoidalPreadditive.whiskerLeft_zero,
        zero_comp, comp_zero]
    have : Subsingleton (𝟙_ C ⟶ A) :=
      ⟨fun v w => by rw [← Category.comp_id v, ← Category.comp_id w, h1, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at hconn
    exact zero_ne_one hconn
  have hspan := (finrank_eq_one_iff_of_nonzero' η[A] hη).mp hconn
  have hval : ∀ c : k, (algebraMap k (End (𝟙_ (LocalModules A))) c).asHom.hom.f = c • 𝟙 A := fun c => rfl
  constructor
  · intro c d hcd
    have h : η[A] ≫ (c • 𝟙 A) = η[A] ≫ (d • 𝟙 A) := by rw [← hval, ← hval, hcd]
    rw [Linear.comp_smul, Linear.comp_smul, Category.comp_id, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_right hη)
  · intro f
    obtain ⟨c, hc⟩ := hspan (η[A] ≫ f.asHom.hom.f)
    refine ⟨c, End.ext (hom_ext ?_)⟩
    have hf : μ[A] ≫ f.asHom.hom.f = f.asHom.hom.f ▷ A ≫ μ[A] := hom_comm f.asHom
    have hc' : μ[A] ≫ (algebraMap k (End (𝟙_ (LocalModules A))) c).asHom.hom.f =
        (algebraMap k (End (𝟙_ (LocalModules A))) c).asHom.hom.f ▷ A ≫ μ[A] :=
      hom_comm (algebraMap k (End (𝟙_ (LocalModules A))) c).asHom
    rw [eq_one_comp_whiskerRight μ[A] hf, eq_one_comp_whiskerRight μ[A] hc', ← hc, hval,
      Linear.comp_smul, Category.comp_id]

end Unit

section Rigid

variable [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Local modules over a separable commutative algebra `A` of a rigid braided category with
split idempotents have left and right duals when the underlying object of every local module
centralizes `A`: a local module is a retract of the free module on its underlying object `Y`,
and the free module on `Y` is dual to the free modules on the duals of `Y`. -/
theorem nonempty_rigidCategory [RigidCategory C] [IsIdempotentComplete C]
    (hA : IsSeparableAlgebra A) (hloc : ∀ N : LocalModules A, Centralizes N.obj.A A) :
    Nonempty (RigidCategory (LocalModules A)) := by
  have := isIdempotentComplete (C := C) A
  let Q : ObjectProperty C := fun Y => Y = A
  let G : (braidedCentralizer Q).FullSubcategory ⥤ C := (braidedCentralizer Q).ι
  have hG : ∀ d, Centralizes (G.obj d) A := fun d => d.property A rfl
  let F : (braidedCentralizer Q).FullSubcategory ⥤ LocalModules A := freeOn G A hG
  have hR : ∀ N : LocalModules A, Nonempty (HasRightDual N) := by
    intro N
    let d : (braidedCentralizer Q).FullSubcategory :=
      ⟨N.obj.A, fun Y hY => by rw [show Y = A from hY]; exact hloc N⟩
    obtain ⟨i, r, hir⟩ := exists_retract_free hA N (hloc N)
    let _ : ExactPairing (F.obj d) (F.obj dᘁ) := CatLib.mapExactPairing F d dᘁ
    let _ : HasRightDual (F.obj d) := ⟨F.obj dᘁ⟩
    exact HasRightDual.nonempty_of_retract (Z := F.obj d) i r hir
  have hL : ∀ N : LocalModules A, Nonempty (HasLeftDual N) := by
    intro N
    let d : (braidedCentralizer Q).FullSubcategory :=
      ⟨N.obj.A, fun Y hY => by rw [show Y = A from hY]; exact hloc N⟩
    obtain ⟨i, r, hir⟩ := exists_retract_free hA N (hloc N)
    let _ : ExactPairing (F.obj (ᘁd)) (F.obj d) := CatLib.mapExactPairing F (ᘁd) d
    let _ : HasLeftDual (F.obj d) := ⟨F.obj (ᘁd)⟩
    exact HasLeftDual.nonempty_of_retract (Z := F.obj d) i r hir
  exact ⟨{ rightDual := fun N => (hR N).some, leftDual := fun N => (hL N).some }⟩

end Rigid

section Fusion

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [AdmitsFusion k C]
variable [MonoidalPreadditive C]

include k in
/-- In a braided fusion category, let the underlying object of every local module over the
commutative algebra `A` centralize `A`.  Then finitely many local modules (the free modules on
the simple objects that centralize `A`) map non-trivially to every non-zero local module. -/
theorem exists_generators [IsCommMonObj A] (hloc : ∀ N : LocalModules A, Centralizes N.obj.A A) :
    ∃ (J : Type) (_ : Finite J) (G : J → LocalModules A),
      ∀ N : LocalModules A, 𝟙 N ≠ 0 → ∃ (j : J) (f : G j ⟶ N), f ≠ 0 := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨n, S, -, hS⟩ := AdmitsFiniteAbelian.simple_representatives (k := k) (C := C)
  refine ⟨{ j : Fin n // Centralizes (S j) A }, inferInstance, fun j => free A (S j.1) j.2,
    fun N hN => ?_⟩
  obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := CatLib.HasSimpleBiproducts.decompose N.obj.A
  have hX : 𝟙 N.obj.A ≠ 0 := fun h => hN (hom_ext h)
  -- the decomposition of the underlying object has at least one simple summand
  have hm : 0 < m := by
    by_contra h0
    obtain rfl : m = 0 := by omega
    refine hX ?_
    have h1 : 𝟙 b.pt = 0 := hb.isLimit.hom_ext fun ⟨i⟩ => i.elim0
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, h1, zero_comp, comp_zero]
  have := hT ⟨0, hm⟩
  obtain ⟨j, ⟨φ⟩⟩ := hS (T ⟨0, hm⟩) (hT ⟨0, hm⟩)
  -- a simple object of the list is a direct summand of the underlying object
  have hret : (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv) ≫ e.hom ≫ b.π ⟨0, hm⟩ ≫ φ.hom = 𝟙 (S j) := by
    simp
  have hj : Centralizes (S j) A := Centralizes.of_retract ⟨_, _, hret⟩ (hloc N)
  have hg : φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv ≠ 0 := by
    intro h
    rw [h, zero_comp] at hret
    have h2 : 𝟙 (T ⟨0, hm⟩) = 0 := by
      rw [← φ.hom_inv_id, ← Category.comp_id φ.hom, ← hret, comp_zero, zero_comp]
    exact id_nonzero (T ⟨0, hm⟩) h2
  -- its extension to the free module is not zero: it restricts to that morphism
  refine ⟨⟨j, hj⟩, freeDesc hj N (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv), fun h => hg ?_⟩
  rw [← freeGen_freeDesc hj N (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv), h, zero_val, comp_zero]

variable [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The local modules over a separable connected commutative algebra `A` of a braided fusion
category form a fusion category, provided the underlying object of every local module
centralizes `A`. -/
theorem isFusion_of_centralize (A : C) [MonObj A] [IsCommMonObj A] (hsep : IsSeparableAlgebra A)
    (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1)
    (hloc : ∀ N : LocalModules A, Centralizes N.obj.A A) : AdmitsFusion k (LocalModules A) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hbi : HasFiniteBiproducts C := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have hic : IsIdempotentComplete C := by
    let := AdmitsLocallyFinite.toAbelian k C
    infer_instance
  have : HasFiniteBiproducts (LocalModules A) := hasFiniteBiproducts A
  have : IsIdempotentComplete (LocalModules A) := isIdempotentComplete A
  have hfin : ∀ M N : LocalModules A, Module.Finite k (M ⟶ N) := fun M N =>
    haveI : Module.Finite k (M.obj.A ⟶ N.obj.A) := AdmitsLocallyFinite.finite_hom _ _
    finite_hom k M N
  obtain ⟨J, hJ, G, hG⟩ := exists_generators k hloc
  let _ := AdmitsMultitensor.rigidCategory k C
  exact SemisimpleAbelian.isFusion_of_regular k
    (fun f => exists_comp_comp_eq hsep
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f)
    hfin G hG (nonempty_rigidCategory hsep hloc) monoidalPreadditive (monoidalLinear k)
    (bijective_algebraMap_end_unit k hconn)

/-- The local modules over a condensable algebra `A` of a braided fusion category form a
fusion category, provided the underlying object of every local module centralizes `A`. -/
theorem isFusion_of_isCondensable (A : C) [MonObj A] [IsCommMonObj A] (hA : IsCondensable k A)
    (hloc : ∀ N : LocalModules A, Centralizes N.obj.A A) : AdmitsFusion k (LocalModules A) :=
  isFusion_of_centralize k A hA.2.1 hA.2.2 hloc

end Fusion

end CatLib.LocalModules
