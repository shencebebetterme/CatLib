/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-! # Left adjoints and corepresentability for finite abelian categories (§1.8) -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false

universe w v u
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [FiniteAbelianCategory k C]

include k in
/-- Dualizing the vector spaces of maps from a projective generator yields an
injective cogenerator. Its representing object exists by finite presentation. -/
theorem FiniteAbelianCategory.exists_injective_coseparator : ∃ I : C, Injective I ∧ IsCoseparator I := by
  classical
  obtain ⟨P, proj, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  let F := (linearCoyoneda k C).obj (op P)
  let : PreservesFiniteColimits F := (Functor.preservesFiniteColimits_tfae F).out 1 4 |>.1 (by
    intro S hs
    let := hs.epi_g
    constructor
    · apply (ShortComplex.moduleCat_exact_iff_ker_sub_range _).2
      intro a z
      exact ⟨hs.exact.liftFromProjective a z, hs.exact.liftFromProjective_comp _ _⟩
    · apply (ModuleCat.epi_iff_surjective _).2
      intro a
      exact ⟨Projective.factorThru a S.g, Projective.factorThru_comp _ _⟩)
  let : FiniteDimensional k (F.obj P →ₗ[k] F.obj P) := inferInstanceAs
    (FiniteDimensional k ((P ⟶ P) →ₗ[k] (P ⟶ P)))
  let : FiniteDimensional k (F.obj P ⟶ F.obj P) := Module.Finite.of_surjective
    (ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap (ModuleCat.homLinearEquiv (S := k)).symm.surjective
  obtain ⟨I, ⟨rep⟩⟩ := FiniteRightAdjoint.representable_of_separator k F P sep (F.obj P)
  let E (X : C) : (X ⟶ I) ≃ (F.obj X ⟶ F.obj P) := rep.homEquiv
  have nat {X Y : C} (f : X ⟶ Y) (g : Y ⟶ I) : E X (f ≫ g) = F.map f ≫ E Y g :=
    rep.homEquiv_comp f g
  have e0 (X : C) : E X 0 = 0 := by
    rw [show (0 : X ⟶ I) = (0 : X ⟶ I) ≫ 𝟙 I by simp, nat, Functor.map_zero, zero_comp]
  refine ⟨I, ?_, (Preadditive.isCoseparator_iff I).2 ?_⟩
  · constructor
    intro X Y g f hf
    have hinj : Function.Injective (F.map f).hom := fun a b h => (cancel_mono f).1 h
    obtain ⟨s, hs⟩ := (F.map f).hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    have split : F.map f ≫ ModuleCat.ofHom s = 𝟙 _ := ModuleCat.hom_ext hs
    refine ⟨(E Y).symm (ModuleCat.ofHom s ≫ E X g), (E X).injective ?_⟩
    rw [nat, Equiv.apply_symm_apply, ← Category.assoc, split, Category.id_comp]
  · intro X Y f kill
    apply (Preadditive.isSeparator_iff P).1 sep
    intro q
    by_contra ne
    obtain ⟨a, ha⟩ := Module.Projective.exists_dual_eq_one k ne
    let b : F.obj Y ⟶ F.obj P := ModuleCat.ofHom (a.smulRight (𝟙 P))
    have z := congrArg (E X) (kill ((E Y).symm b))
    rw [nat, Equiv.apply_symm_apply, e0] at z
    have idz : 𝟙 P = 0 := by
      have h := congrArg (fun g : F.obj X ⟶ F.obj P => g.hom q) z
      change a (q ≫ f) • 𝟙 P = 0 at h
      simpa [ha] using h
    exact ne (by rw [← Category.id_comp (q ≫ f), idz, zero_comp])

namespace FiniteLeftAdjoint

variable {D : Type*} [Category* D] [Abelian D] [Linear k D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]

omit [FiniteAbelianCategory k C] in
private def unopHomEquiv (X Y : Cᵒᵖ) : (X ⟶ Y) ≃ₗ[k] (Y.unop ⟶ X.unop) where
  toFun f := f.unop
  invFun g := g.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dual of the finite-presentation argument represents maps out of a fixed
target object into a left-exact functor. Only these spaces of maps need be finite. -/
theorem corepresentable (n : D) [∀ X : C, FiniteDimensional k (n ⟶ F.obj X)] :
    ∃ T, Nonempty ((F ⋙ coyoneda.obj (op n)).CorepresentableBy T) := by
  obtain ⟨I, inj, cog⟩ := FiniteAbelianCategory.exists_injective_coseparator (C := C) k
  let := Injective.injective_iff_projective_op.mp inj
  let : F.op.Additive := ⟨fun {X Y f g} => Quiver.Hom.unop_inj (F.map_add (f := f.unop) (g := g.unop))⟩
  let : F.op.Linear k := ⟨fun f r => Quiver.Hom.unop_inj (F.map_smul r f.unop)⟩
  let := preservesFiniteColimits_op F
  let (X Y : Cᵒᵖ) : FiniteDimensional k (X ⟶ Y) :=
    Module.Finite.of_surjective (unopHomEquiv k X Y).symm.toLinearMap (unopHomEquiv k X Y).symm.surjective
  let : FiniteDimensional k (F.op.obj (op I) ⟶ op n) :=
    Module.Finite.of_surjective (unopHomEquiv k (op (F.obj I)) (op n)).symm.toLinearMap
      (unopHomEquiv k (op (F.obj I)) (op n)).symm.surjective
  obtain ⟨T, ⟨rep⟩⟩ := FiniteRightAdjoint.representable_of_separator k F.op (op I)
    ((isSeparator_op_iff I).2 cog) (op n)
  let E (X : C) : (op X ⟶ T) ≃ (F.op.obj (op X) ⟶ op n) := rep.homEquiv
  refine ⟨T.unop, ⟨{
    homEquiv := fun {X} => Quiver.Hom.opEquiv.trans ((E X).trans Quiver.Hom.opEquiv.symm)
    homEquiv_comp := fun f g => ?_ }⟩⟩
  exact congrArg Quiver.Hom.unop (rep.homEquiv_comp f.op g.op)

/-- A left-exact linear functor from a finite abelian category to a locally finite
category admits a left adjoint. -/
theorem isRightAdjoint [LocallyFinite k D] : F.IsRightAdjoint := by
  apply Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
  funext n
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨T, ⟨rep⟩⟩ := corepresentable k F n
  exact rep.isCorepresentable

/-- EGNO 1.8.11. A left-exact linear functor into finite vector spaces is
naturally the linear Hom from a single object of the source. The two Hom
universes may differ. -/
theorem vectorFunctor_represented (V : C ⥤ ModuleCat.{w} k) [V.Additive] [V.Linear k]
    [PreservesFiniteLimits V] [∀ X, FiniteDimensional k (V.obj X)] :
    ∃ T : C, ∃ E : ∀ X, (T ⟶ X) ≃ₗ[k] V.obj X,
      ∀ {X Y : C} (g : T ⟶ X) (f : X ⟶ Y), E Y (g ≫ f) = (V.map f).hom (E X g) := by
  let L := ModuleCat.of k k
  let line (X : C) : (L ⟶ V.obj X) ≃ₗ[k] V.obj X :=
    ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k _)
  let (X : C) : FiniteDimensional k (L ⟶ V.obj X) :=
    Module.Finite.of_surjective (line X).symm.toLinearMap (line X).symm.surjective
  obtain ⟨T, ⟨rep⟩⟩ := corepresentable k V L
  let E (X : C) : (T ⟶ X) ≃ (L ⟶ V.obj X) := rep.homEquiv
  let v := (line T) (E T (𝟙 T))
  let linear (X : C) : (T ⟶ X) →ₗ[k] V.obj X := {
    toFun := fun f => (V.map f).hom v
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have eval (X : C) (f : T ⟶ X) : linear X f = line X (E X f) := by
    have e : E X f = E T (𝟙 T) ≫ V.map f := by
      simpa only [Category.id_comp] using! rep.homEquiv_comp f (𝟙 T)
    rw [e]
    rfl
  have bij (X : C) : Function.Bijective (linear X) := by
    have eq : (linear X : (T ⟶ X) → V.obj X) = (line X) ∘ (E X) := funext (eval X)
    rw [eq]
    exact (line X).bijective.comp (E X).bijective
  refine ⟨T, fun X => LinearEquiv.ofBijective (linear X) (bij X), ?_⟩
  intro X Y g f
  change (V.map (g ≫ f)).hom v = (V.map f).hom ((V.map g).hom v)
  rw [V.map_comp]
  rfl

end FiniteLeftAdjoint

end CatLib
