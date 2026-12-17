/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:32:38 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.ModuleSeparator
public import Mathlib.CategoryTheory.Monad.EquivMon

/-! # Translations of modules over the regular function algebra (EGNO 7.12.20)

Precomposing a left action by right translation gives an equivalent
module structure. The degree-`g` maps are morphisms from this translated
module to the original module. Hence for a simple module, nonzero
homogeneous maps are invertible and the degree-one maps are scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations.ModuleFrame

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits MonoidalOpposite
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] endofunctorMonoidalCategory

universe u w
variable {k G : Type u} [Field k] [Group G] [Fintype G]
  {M : Type w} [Category.{u} M] [MonoidalLeftAction (FDRep k G) M]
local notation "A" => Mon.X (functionAlgebra k G)
local notation "T" => leftActionMonad M (A)
variable (S : CatLib.LeftActionModules M (functionAlgebra k G).X)

/-- Translate the algebra action, keeping the carrier fixed. -/
def proj (g : G) : (A) ⊙ₗ S.A ⟶ S.A := translate k G g ⊵ₗ S.A ≫ S.a

@[simp] theorem proj_one : proj S 1 = S.a := by
  have e : translate k G 1 = 𝟙 (A) :=
    congrArg (fun t => t.asHom.hom) (map_one (rightTranslation k G))
  rw [proj, e, id_actionHomLeft, Category.id_comp]

@[reassoc] theorem proj_mul (g h : G) :
    proj S (g * h) = translate k G h ⊵ₗ S.A ≫ proj S g := by
  have e : translate k G (g * h) = translate k G h ≫ translate k G g :=
    congrArg (fun t => t.asHom.hom) (map_mul (rightTranslation k G) g h)
  rw [proj, proj, e, comp_actionHomLeft, Category.assoc]

/-- Right translation as an automorphism of the function algebra. -/
def translationIso (k : Type u) [Field k] (g : G) : functionAlgebra k G ≅ functionAlgebra k G where
  hom := (rightTranslation k G g).asHom
  inv := (rightTranslation k G g⁻¹).asHom
  hom_inv_id := congrArg End.asHom ((map_mul (rightTranslation k G) g⁻¹ g).symm.trans
    (by rw [inv_mul_cancel, map_one]; rfl))
  inv_hom_id := congrArg End.asHom ((map_mul (rightTranslation k G) g g⁻¹).symm.trans
    (by rw [mul_inv_cancel, map_one]; rfl))

/-- Restricting scalars by an algebra automorphism gives an autoequivalence of modules. -/
def translation (k : Type u) [Field k] (M : Type w) [Category.{u} M]
    [MonoidalLeftAction (FDRep k G) M] (g : G) :
    LeftActionModules M (functionAlgebra k G).X ≌ LeftActionModules M (functionAlgebra k G).X :=
  Monad.algebraEquivOfIsoMonads
    (((curriedActionMop (FDRep k G) M).mapMon ⋙ (MonObj.mopEquiv (M ⥤ M)).inverse ⋙
      Monad.monToMonad M).mapIso (translationIso k g)).symm

theorem translation_action (g : G) : ((translation k M g).functor.obj S).a = proj S g := rfl

@[reassoc] theorem proj_assoc (g : G) :
    (A) ⊴ₗ proj S g ≫ proj S g = (αₗ (A) (A) S.A).inv ≫ pointwise k G ⊵ₗ S.A ≫ proj S g := by
  rw [← Category.assoc]
  exact ((translation k M g).functor.obj S).assoc.symm

variable [Abelian M] [Linear k M] [LinearModuleCategory (FDRep k G) M k]

/-- Intertwiners from the translated action to the original action. -/
def degree (g : G) : Submodule k (S.A ⟶ S.A) where
  carrier := {f | proj S g ≫ f = (actionLeft M (A)).map f ≫ S.a}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Functor.map_zero, comp_zero, zero_comp]
  add_mem' := by
    intro f f' hf hf'
    simp only [Set.mem_ofPred_eq] at *
    rw [Preadditive.comp_add, hf, hf', Functor.map_add, Preadditive.add_comp]
  smul_mem' := by
    intro r f hf
    simp only [Set.mem_ofPred_eq] at *
    rw [Linear.comp_smul, hf, Functor.map_smul, Linear.smul_comp]

theorem mem_degree_iff (g : G) (f : S.A ⟶ S.A) :
    f ∈ degree S g ↔ proj S g ≫ f = (A) ⊴ₗ f ≫ S.a := Iff.rfl

theorem id_mem : 𝟙 S.A ∈ degree S 1 := by
  rw [mem_degree_iff, proj_one, actionHomRight_id, Category.id_comp, Category.comp_id]

/-- Translation is contravariant in the algebra automorphism, so diagrammatic
composition multiplies the labels in their displayed order. -/
theorem mul_mem (g h : G) (f f' : S.A ⟶ S.A) (hf : f ∈ degree S g)
    (hf' : f' ∈ degree S h) : f ≫ f' ∈ degree S (g * h) := by
  rw [mem_degree_iff] at hf hf' ⊢
  rw [proj_mul, Category.assoc, ← Category.assoc (proj S g), hf, Category.assoc,
    ← action_exchange_assoc, ← Category.assoc (translate k G h ⊵ₗ S.A), ← proj,
    hf', actionHomRight_comp, Category.assoc]

variable [Simple S]

/-- Schur's lemma applied between the translated simple module and the original one. -/
theorem isIso_of_mem (g : G) (f : S.A ⟶ S.A) (hf : f ∈ degree S g) (nf : f ≠ 0) :
    IsIso f := by
  let := (actionLeft_exact (M := M) (A)).2
  let : Simple ((translation k M g).functor.obj S) := simple_obj _ S
  let a : (translation k M g).functor.obj S ⟶ S := ⟨f, hf.symm⟩
  have na : a ≠ 0 := fun e => nf (congrArg (fun t => t.f) e)
  let := isIso_of_hom_simple na
  exact inferInstanceAs (IsIso ((T).forget.map a))

/-- In degree one we have ordinary module endomorphisms, hence scalars over
an algebraically closed field. -/
theorem scalar_of_mem [IsAlgClosed k] (f : S.A ⟶ S.A) (hf : f ∈ degree S 1) :
    ∃ a : k, f = a • 𝟙 S.A := by
  let := (actionLeft_exact (M := M) (A)).2
  rw [mem_degree_iff, proj_one] at hf
  let a : S ⟶ S := ⟨f, hf.symm⟩
  let : FiniteDimensional k (S ⟶ S) :=
    FiniteDimensional.of_injective ((T).forget.mapLinearMap k) (T).forget.map_injective
  obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k a
  exact ⟨r, congrArg (fun t => t.f) hr.symm⟩

end CatLib.FiniteGroupRepresentations.ModuleFrame
