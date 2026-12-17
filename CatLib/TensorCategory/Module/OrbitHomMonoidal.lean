/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:44:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitHom
public import CatLib.CategoryTheory.Abelian.GeneratorComparison
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.Module.InternalGenerator
public import CatLib.TensorCategory.Reconstruction.FiniteFiberFunctor

/-! # Reconstruction at a simple generator

A linear equivalence with finite-dimensional vector spaces is represented
by a simple object m. At the generator, the comparison for Hom(m,−)
is the unit constraint for a vector space. Right exactness extends this
calculation to every object, yielding a strong monoidal orbit functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrbitHom
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxMonoidal
open scoped MonoidalLeftAction TensorProduct CatLib.FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false

universe u w
variable (k : Type u) [Field k] {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]

section
variable [LocallyFinite k M] (m : M) (E : M ≌ FGModuleCat.{u} k) [E.functor.Linear k]

include E in
/-- A simple object in a linear copy of Vec represents the equivalence. -/
theorem hom_isEquivalence [Simple m] : (hom k m).IsEquivalence := by
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have := simple_obj E.functor m
  obtain ⟨e⟩ := FiniteVectorSpaces.line_iso_simple k (E.functor.obj m)
  let t (n : M) : (m ⟶ n) →ₗ[k] E.functor.obj n := {
    toFun f := (e.hom ≫ E.functor.map f).hom.hom (1 : k)
    map_add' := by
      intro f g
      rw [E.functor.map_add, Preadditive.comp_add]
      rfl
    map_smul' := by
      intro r f
      rw [E.functor.map_smul, Linear.comp_smul]
      rfl }
  have bij (n : M) : Function.Bijective (t n) := by
    constructor
    · intro f g h
      apply E.functor.map_injective
      apply (cancel_epi e.hom).mp
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      rw [← mul_one (r : k), ← smul_eq_mul, map_smul, map_smul]
      exact congrArg (r • ·) h
    · intro v
      let f : FGModuleCat.of k k ⟶ E.functor.obj n :=
        FGModuleCat.ofHom (LinearMap.toSpanSingleton k _ v)
      refine ⟨E.functor.preimage (e.inv ≫ f), ?_⟩
      change (e.hom ≫ E.functor.map _).hom.hom (1 : k) = v
      rw [E.functor.map_preimage, Iso.hom_inv_id_assoc]
      exact one_smul k v
  let i : hom k m ≅ E.functor := NatIso.ofComponents
    (fun n => (LinearEquiv.ofBijective (t n) (bij n)).toFGModuleCatIso) (by
      intro n p f
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      change (e.hom ≫ E.functor.map (g ≫ f)).hom.hom (1 : k) =
        ((e.hom ≫ E.functor.map g) ≫ E.functor.map f).hom.hom (1 : k)
      rw [E.functor.map_comp, Category.assoc])
  exact Functor.isEquivalence_of_iso i.symm

theorem separator [(hom k m).Faithful] : IsSeparator m := by
  apply (Preadditive.isSeparator_iff m).mpr
  intro X Y f h
  apply (hom k m).map_injective
  rw [(hom k m).map_zero]
  apply FGModuleCat.hom_ext
  exact LinearMap.ext fun p => h p

end

variable (C : Type*) [Category.{u} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k] (m : M)

variable [IsAlgClosed k] [Simple m]

/-- At the generator the inverse sends f to f ⊗ id. -/
theorem comparison_generator (X : C) : IsIso (comparison k C m X m) := by
  let L := (comparison k C m X m).hom.hom
  let R : (m ⟶ X ⊙ₗ m) →ₗ[k] ((m ⟶ X ⊙ₗ m) ⊗[k] (m ⟶ m)) :=
    TensorProduct.mk k _ _ |>.flip (𝟙 m)
  have l : Function.LeftInverse R L := by
    suffices R.comp L = LinearMap.id from fun a => LinearMap.congr_fun this a
    apply TensorProduct.ext'
    intro f g
    obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id k (show m ⟶ m from g)
    change (f ≫ X ⊴ₗ g) ⊗ₜ[k] (𝟙 m) = f ⊗ₜ[k] g
    have sm : X ⊴ₗ (a • 𝟙 m) = a • X ⊴ₗ 𝟙 m := (actionLeft M X).map_smul a _
    erw [← ha, sm, actionHomRight_id, Linear.comp_smul, Category.comp_id,
      TensorProduct.smul_tmul]
  have r : Function.RightInverse R L := by
    intro f
    change f ≫ X ⊴ₗ 𝟙 m = f
    erw [actionHomRight_id, Category.comp_id]
  exact inferInstanceAs (IsIso (LinearEquiv.ofBijective L
    ⟨l.injective, r.surjective⟩).toFGModuleCatIso.hom)

variable [RigidCategory C] [(hom k m).IsEquivalence]

theorem comparison_isIso (X : C) (n : M) : IsIso (comparison k C m X n) := by
  let : Projective m := (hom k m).projective_of_map_projective
    (FiniteVectorSpaces.projective k _)
  let gen : GeneratesByFiniteSums m := fun Y =>
    ⟨_, _, FiniteRightAdjoint.epi_basisDesc k m Y (separator k m)⟩
  let := (actionLeft_exact (M := M) X).2
  let := (tensorLeftAdjunction ((functor k C m).obj X) (((functor k C m).obj X)ᘁ)).isLeftAdjoint
  let t : hom k m ⋙ tensorLeft ((functor k C m).obj X) ⟶ actionLeft M X ⋙ hom k m := {
    app := comparison k C m X
    naturality := by
      intro Y Z f
      apply FGModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a b
      change a ≫ X ⊴ₗ (b ≫ f) = (a ≫ X ⊴ₗ b) ≫ X ⊴ₗ f
      rw [actionHomRight_comp, Category.assoc] }
  let : IsIso (t.app m) := comparison_generator k C m X
  let : IsIso t := TensorPresentation.isIso_of_generator gen t
  exact ((asIso t).app n).isIso_hom

omit [RigidCategory C] [(hom k m).IsEquivalence] in
theorem unit_isIso : IsIso (ε (functor k C m)) := by
  let L := (ε (functor k C m)).hom.hom
  have nz : (λₗ[C] m).inv ≠ 0 := fun h => Simple.not_isZero m
    (IsZero.of_mono_eq_zero _ h)
  have bij : Function.Bijective L := by
    refine ⟨fun a b e => ?_, fun f => ?_⟩
    · exact (smul_left_injective k nz) e
    · obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id k (f ≫ (λₗ[C] m).hom)
      refine ⟨a, ?_⟩
      change a • (λₗ[C] m).inv = f
      apply (cancel_mono (λₗ[C] m).hom).mp
      rw [Linear.smul_comp, Iso.inv_hom_id, ha]
  exact inferInstanceAs (IsIso (LinearEquiv.ofBijective L bij).toFGModuleCatIso.hom)

/-- A simple generator makes the lax tensor constraints invertible. -/
@[instance_reducible] def monoidal : (functor k C m).Monoidal := by
  let := unit_isIso k C m
  let (X Y : C) : IsIso (μ (functor k C m) X Y) := by
    let := comparison_isIso k C m X (Y ⊙ₗ m)
    exact inferInstanceAs (IsIso (comparison k C m X (Y ⊙ₗ m) ≫
      (hom k m).map (αₗ X Y m).inv))
  exact Functor.Monoidal.ofLaxMonoidal _

end CatLib.OrbitHom
