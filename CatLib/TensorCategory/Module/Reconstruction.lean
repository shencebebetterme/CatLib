/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:15:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularAlgebraModule

public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.Module.InternalEnd
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import Mathlib.CategoryTheory.Monad.Monadicity

/-! # Reconstruction by an internal endomorphism algebra

The internal Hom out of a separator detects morphisms. On a semisimple
abelian module category it preserves coequalizers. Beck's theorem therefore
applies to the action adjunction. Rigidity identifies its monad with right
tensoring by the internal End algebra (EGNO, *Tensor Categories*, §7.10).
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

section
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
variable {m : M} {H : M → C} (h : ∀ n, ModuleInternalHom C m n (H n))

/-- If every evaluation `[m,n] ⊙ m → n` is epic, then `[m,−]` is faithful. -/
theorem faithful_of_epi_eval [∀ n, Epi (h n).eval] : (functor h).Faithful where
  map_injective {a b} f g w := by
    apply (cancel_epi (h a).eval).mp
    rw [← functor_map_eval h f, w, functor_map_eval]

/-- A separator in the module category makes its internal Hom faithful. -/
theorem faithful_of_separator (hm : IsSeparator m) : (functor h).Faithful where
  map_injective {a b} f g eq := by
    apply hm.def f g
    intro t
    let u := (h a).homEquiv.symm ((λₗ[C] m).hom ≫ t)
    have hu : u ⊵ₗ m ≫ (h a).eval = (λₗ[C] m).hom ≫ t :=
      ((h a).homEquiv_eq u).symm.trans ((h a).homEquiv.apply_symm_apply _)
    have test := congrArg (fun v : H a ⟶ H b => u ⊵ₗ m ≫ v ⊵ₗ m ≫ (h b).eval) eq
    apply (cancel_epi (λₗ[C] m).hom).1
    simpa only [functor_map_eval, ← Category.assoc, hu] using test
end

universe v u u'
variable {C : Type u} {M : Type u'} [Category.{v} C] [MonoidalCategory C] [Category.{v} M]
  [MonoidalLeftAction C M]
variable {m : M} {H : M → C} (h : ∀ n, ModuleInternalHom C m n (H n))

variable [RightRigidCategory C]

/-- At each acting object, the internal Hom lineator identifies the two
underlying functors of the reconstruction monad isomorphism. -/
def tensorEndIso :
    ((rightModuleMonad (endAlgebra (h m)).X) : C ⥤ C) ≅ actionRight C m ⋙ functor h :=
  NatIso.ofComponents (fun X => lineator h X m) (by
    intro X Y f
    change f ▷ H m ≫ (lineator h Y m).hom = (lineator h X m).hom ≫ (functor h).map (f ⊵ₗ m)
    apply (h (Y ⊙ₗ m)).homEquiv.injective
    let ev {T : C} (q : T ⟶ H (Y ⊙ₗ m)) :
        (h _).homEquiv q = q ⊵ₗ m ≫ (h _).eval := (h _).homEquiv_eq q
    rw [ev, ev]
    change (f ▷ H m ≫ (lineator h Y m).hom) ⊵ₗ m ≫ _ =
      ((lineator h X m).hom ≫ (functor h).map (f ⊵ₗ m)) ⊵ₗ m ≫ _
    simp [whiskerRight_actionHomLeft, -actionHomLeft_action, lineator_eval,
      lineator_eval_assoc, functor_map_eval, action_exchange, Category.assoc])

variable [Abelian C] [Abelian M]

/-- The action adjunction monad is right tensoring by the internal End. -/
def tensorEndMonadIso :
    rightModuleMonad (endAlgebra (h m)).X ≅ (actionAdjunction h).toMonad :=
  MonadIso.mk (tensorEndIso h) (fun X => by
    apply (h _).homEquiv.injective
    change (h _).homEquiv (((ρ_ X).inv ≫ X ◁ identity (h m)) ≫ (lineator h X m).hom) =
      (h _).homEquiv ((h _).homEquiv.symm (𝟙 _))
    rw [Equiv.apply_symm_apply, (h _).homEquiv_eq]
    change (((ρ_ X).inv ≫ X ◁ identity (h m)) ≫ (lineator h X m).hom) ⊵ₗ m ≫
      (h (X ⊙ₗ m)).eval = 𝟙 _
    simp [lineator_eval, -inv_actionHomLeft, actionIso_inv, Category.assoc, ← actionHomRight_comp])
    (fun X => by
    change ((α_ X (H m) (H m)).hom ≫ X ◁ composition (h m) (h m) (h m)) ≫
      (lineator h X m).hom = ((lineator h X m).hom ▷ H m ≫ (lineator h (H (X ⊙ₗ m)) m).hom) ≫
        (functor h).map ((h (X ⊙ₗ m)).eval)
    apply (h (X ⊙ₗ m)).homEquiv.injective
    let ev {T : C} (q : T ⟶ H (X ⊙ₗ m)) :
        (h _).homEquiv q = q ⊵ₗ m ≫ (h _).eval := (h _).homEquiv_eq q
    rw [ev, ev]
    change (((α_ X (H m) (H m)).hom ≫ X ◁ composition (h m) (h m) (h m)) ≫
      (lineator h X m).hom) ⊵ₗ m ≫ _ =
      (((lineator h X m).hom ▷ H m ≫ (lineator h (H (X ⊙ₗ m)) m).hom) ≫
        (functor h).map ((h (X ⊙ₗ m)).eval)) ⊵ₗ m ≫ _
    simp [lineator_eval, lineator_eval_assoc, functor_map_eval, whiskerRight_actionHomLeft,
      -actionHomLeft_action, actionAssociator_hom, Category.assoc]
    rw [← action_exchange_assoc, lineator_eval,
      ← actionHomRight_comp X (composition (h m) (h m) (h m) ⊵ₗ m), composition_eval]
    simp [Category.assoc])

/-- If `[m,−]` is faithful and preserves finite colimits, Beck comparison
gives `M ≃ C_[m,m]`. The object `m` may generate under the action of `C`. -/
def reconstructionOfFaithful [(functor h).Faithful] [PreservesFiniteColimits (functor h)] :
    M ≌ RightModules (endAlgebra (h m)).X := by
  letI : (functor h).ReflectsIsomorphisms := ⟨fun f _ => by
    have : Mono f := (functor h).mono_of_mono_map inferInstance
    have : Epi f := (functor h).epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi f⟩
  letI : Monad.PreservesColimitOfIsReflexivePair (functor h) := ⟨fun _ _ => inferInstance⟩
  letI := (Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms
    (actionAdjunction h)).eqv
  exact (Monad.comparison (actionAdjunction h)).asEquivalence.trans
    (Monad.algebraEquivOfIsoMonads (tensorEndMonadIso h).symm)

/-- Internal Hom out of a separator realizes a semisimple module category
as right modules over its internal End. -/
def reconstruction (hm : IsSeparator m) (ss : ∀ n : M, IsFiniteSemisimple n) :
    M ≌ RightModules (endAlgebra (h m)).X := by
  letI : ∀ n : M, Projective n := projective_of_semisimple ss
  letI := faithful_of_separator h hm
  letI := (exact_of_all_projective (functor h)).2
  exact reconstructionOfFaithful h

/-- The comparison sends an object to its internal Hom out of the generator,
with the right action by precomposition. -/
def comparison : M ⥤ RightModules (endAlgebra (h m)).X :=
  Monad.comparison (actionAdjunction h) ⋙
    (Monad.algebraEquivOfIsoMonads (tensorEndMonadIso h).symm).functor

omit [Abelian C] [Abelian M] in
@[simp] theorem comparison_obj (n : M) : ((comparison h).obj n).A = H n := rfl

omit [Abelian C] [Abelian M] in
theorem comparison_action (n : M) : ((comparison h).obj n).a = composition (h n) (h m) (h n) := by
  change (lineator h (H n) m).hom ≫ (functor h).map ((h n).eval) = _
  apply (h n).homEquiv.injective
  change (h n).homEquiv _ = (h n).homEquiv ((h n).homEquiv.symm _)
  rw [Equiv.apply_symm_apply, (h n).homEquiv_eq]
  change ((lineator h (H n) m).hom ≫ (functor h).map _) ⊵ₗ m ≫ (h n).eval = _
  simp [functor_map_eval, lineator_eval_assoc, Category.assoc]

omit [Abelian C] [Abelian M] in
/-- The comparison sends its generator `m` to the regular right module over
`[m,m]`, since its action is internal composition. -/
def comparisonGeneratorIso : (comparison h).obj m ≅ RightModules.regular (endAlgebra (h m)).X :=
  Monad.Algebra.isoMk (Iso.refl _) (by
    change 𝟙 (H m) ▷ H m ≫ composition (h m) (h m) (h m) = ((comparison h).obj m).a ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.comp_id, comparison_action])

/-- The lineator of the internal Hom is right-linear for the action by composition. -/
def comparisonLineator (X : C) (n : M) :
    X ⊙ₗ (comparison h).obj n ≅ (comparison h).obj (X ⊙ₗ n) :=
  Monad.Algebra.isoMk (lineator h X n) (by
    change (lineator h X n).hom ▷ H m ≫ ((comparison h).obj (X ⊙ₗ n)).a =
      ((α_ X (H n) (H m)).hom ≫ X ◁ ((comparison h).obj n).a) ≫ (lineator h X n).hom
    rw [comparison_action, comparison_action]
    apply (h (X ⊙ₗ n)).homEquiv.injective
    have ev {T : C} (q : T ⟶ H (X ⊙ₗ n)) :
        (h _).homEquiv q = q ⊵ₗ m ≫ (h _).eval := (h _).homEquiv_eq q
    rw [ev, ev]
    simp [whiskerRight_actionHomLeft, -actionHomLeft_action, lineator_eval, actionAssociator_hom,
      Category.assoc]
    rw [← action_exchange_assoc, lineator_eval]
    rw [← actionHomRight_comp X
      (composition (h n) (h m) (h n) ⊵ₗ m), composition_eval]
    simp [Category.assoc])

/-- The comparison functor commutes coherently with the module action. -/
def comparisonModuleFunctor : ModuleFunctor C M (RightModules (endAlgebra (h m)).X) := by
  let F := comparison h
  letI : (functor h).LaxLeftLinear C := lax h
  letI : F.LaxLeftLinear C := {
    μₗ := fun X n => (comparisonLineator h X n).hom
    μₗ_naturality_left := by
      intro X Y f n
      apply Monad.Algebra.Hom.ext
      change (f ⊗ₘ 𝟙 (H n)) ≫ (lineator h Y n).hom = (lineator h X n).hom ≫ (functor h).map _
      rw [tensorHom_id]
      exact Functor.LaxLeftLinear.μₗ_naturality_left (functor h) f n
    μₗ_naturality_right := by
      intro X n p f
      apply Monad.Algebra.Hom.ext
      change (𝟙 X ⊗ₘ (functor h).map f) ≫ (lineator h X p).hom = (lineator h X n).hom ≫ (functor h).map _
      rw [id_tensorHom]
      exact Functor.LaxLeftLinear.μₗ_naturality_right (functor h) X f
    μₗ_associativity := by
      intro X Y n
      apply Monad.Algebra.Hom.ext
      change (lineator h (X ⊗ Y) n).hom ≫ (functor h).map _ =
        (α_ X Y (H n)).hom ≫ (𝟙 X ⊗ₘ (lineator h Y n).hom) ≫ (lineator h X (Y ⊙ₗ n)).hom
      rw [id_tensorHom]
      exact Functor.LaxLeftLinear.μₗ_associativity (functor h) X Y n
    μₗ_unitality := by
      intro n
      apply Monad.Algebra.Hom.ext
      exact Functor.LaxLeftLinear.μₗ_unitality (C := C) (functor h) n }
  letI (X : C) (n : M) : IsIso (Functor.LaxLeftLinear.μₗ F X n) :=
    (comparisonLineator h X n).isIso_hom
  exact { toFunctor := F, linear := leftLinearOfIsIso F }

/-- Reconstruction is an equivalence of module categories. -/
def reconstructionModuleEquivalence (hm : IsSeparator m) (ss : ∀ n : M, IsFiniteSemisimple n) :
    ModuleEquivalence C M (RightModules (endAlgebra (h m)).X) where
  toModuleFunctor := comparisonModuleFunctor h
  isEquivalence := (reconstruction h hm ss).isEquivalence_functor

/-- Every finite semisimple linear module category over a finite right-rigid
abelian monoidal category is equivalent, as a module category, to right
modules over an internal algebra. This includes indecomposable module categories. -/
theorem exists_moduleEquivalence (k : Type*) [Field k] [Linear k C] [Linear k M]
    [FiniteAbelianCategory k C] [FiniteAbelianCategory k M] [LinearModuleCategory C M k]
    (ss : ∀ n : M, IsFiniteSemisimple n) :
    ∃ A : Mon C, Nonempty (ModuleEquivalence C M (RightModules A.X)) := by
  obtain ⟨m, _, hm⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  choose H rep using fun n : M => exists_rep (C := C) k m n
  let t := fun n => (rep n).some
  exact ⟨endAlgebra (t m), ⟨reconstructionModuleEquivalence t hm ss⟩⟩

end CatLib.ModuleInternalHom
