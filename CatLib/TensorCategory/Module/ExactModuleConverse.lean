/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomExactness
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint

/-! # Detecting exact module categories by internal Hom (§7.9.7) -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]

namespace ModuleInternalHom

variable {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))

omit [Abelian C] [Abelian M] in
/-- EGNO 7.9.7(1). To test exactness it already suffices that the covariant
internal Hom preserves epimorphisms. -/
theorem exactAction_of_preservesEpis (e : ∀ m, (functor (h m)).PreservesEpimorphisms) :
    IsExactModuleAction C M := by
  intro P hp m
  constructor
  intro U V a f epi
  let := e m
  let b := (actingHomEquiv (h m V) P).symm a
  let t := Projective.factorThru b ((functor (h m)).map f)
  refine ⟨actingHomEquiv (h m U) P t, ?_⟩
  rw [← homEquiv_postcompose (h m) f, show t ≫ (functor (h m)).map f = b from
    Projective.factorThru_comp _ _]
  exact Equiv.apply_symm_apply _ _

variable [∀ m : M, (actionRight C m).PreservesZeroMorphisms]

theorem exactAction_of_internalHom_exact
    (e : ∀ m (S : ShortComplex M), S.ShortExact → (S.map (functor (h m))).ShortExact) :
    IsExactModuleAction C M := by
  apply exactAction_of_preservesEpis h
  intro m
  constructor
  intro U V f hf
  let S := ShortComplex.kernelSequence f
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
    (inferInstanceAs (Mono (kernel.ι f))) hf
  exact (e m S hs).epi_g

end ModuleInternalHom

variable {N : Type*} [Category* N] [MonoidalLeftAction C N]

/-- Evaluation of the action at one object is a module functor from the regular module. -/
def actionRightModuleFunctor (n : N) : ModuleFunctor C C N where
  toFunctor := actionRight C n
  linear := by
    let F := actionRight C n
    letI : F.LaxLeftLinear C := {
      μₗ := fun X Y => (αₗ X Y n).inv
      μₗ_naturality_left := by intros; simp [F, -actionHomLeft_action, whiskerRight_actionHomLeft]; rfl
      μₗ_naturality_right := by intros; simp [F, whiskerLeft_actionHomLeft]
      μₗ_associativity := by intros; simp [F, -actionHomLeft_action, actionAssociator_hom]; rfl
      μₗ_unitality := by intros; simp [F]; rfl }
    letI (X Y : C) : IsIso (Functor.LaxLeftLinear.μₗ F X Y) := (αₗ X Y n).isIso_inv
    exact ModuleInternalHom.leftLinearOfIsIso F

variable [Abelian N]

omit [MonoidalCategory C] [MonoidalLeftAction C N] in
/-- A functor between abelian categories that preserves epis and monos and
detects zero objects is faithful whenever it is additive. -/
theorem faithful_of_detects_zero (F : C ⥤ N) [F.Additive] [F.PreservesEpimorphisms]
    [F.PreservesMonomorphisms] (detects : ∀ X, IsZero (F.obj X) → IsZero X) : F.Faithful where
  map_injective {U V} a b e := by
    let f := a - b
    have z : F.map f = 0 := by simp [f, e]
    let i := Abelian.image.ι f
    let p := Abelian.factorThruImage f
    have hi : F.map i = 0 := by
      apply (cancel_epi (F.map p)).1
      rw [← F.map_comp, show p ≫ i = f from Abelian.image.fac _, z, comp_zero]
    have zI : IsZero (F.obj (Abelian.image f)) := by
      rw [IsZero.iff_id_eq_zero]
      apply (cancel_mono (F.map i)).1
      simpa using hi
    have zf : f = 0 := by
      rw [← Abelian.image.fac f, (detects _ zI).eq_zero_of_src (Abelian.image.ι f), comp_zero]
    exact sub_eq_zero.mp zf

/-- Over a simple tensor unit, evaluating the action at any nonzero object
detects zero objects, by applying the evaluation epimorphism to that object. -/
theorem actionRight_detects_zero [RightRigidCategory C] [MonoidalPreadditive C] [Simple (𝟙_ C)]
    (n : N) (hn : ¬ IsZero n) [(actionRight C n).PreservesEpimorphisms]
    [∀ X : C, (actionLeft N X).PreservesZeroMorphisms]
    (X : C) (z : IsZero ((actionRight C n).obj X)) : IsZero X := by
  by_contra hX
  let e := ε_ X (Xᘁ)
  let := (coevaluation_mono_evaluation_epi X (Xᘁ) (fun h => hX ((IsZero.iff_id_eq_zero X).2 h))).2
  have zeroTensor : IsZero ((Xᘁ ⊗ X) ⊙ₗ n) :=
    ((actionLeft N (Xᘁ)).map_isZero z).of_iso (αₗ (Xᘁ : C) X n)
  have zeroUnit := IsZero.of_epi ((actionRight C n).map e) zeroTensor
  exact hn (zeroUnit.of_iso (λₗ[C] n).symm)

namespace ModuleInternalHom

variable {m : M} {H : M → C} (t : ∀ n, ModuleInternalHom C m n (H n))

/-- The action at a fixed module object is left adjoint to the internal Hom. -/
def actionAdjunction : actionRight C m ⊣ functor t :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun P n => (actingHomEquiv (t n) P).symm
    homEquiv_naturality_left_symm := fun f g => (t _).homEquiv_comp f g
    homEquiv_naturality_right := by
      intro P u v a f
      apply (actingHomEquiv (t v) P).injective
      rw [homEquiv_postcompose]
      exact (Equiv.apply_symm_apply (actingHomEquiv (t v) P) (a ≫ f)).trans
        (congrArg (· ≫ f) (Equiv.apply_symm_apply (actingHomEquiv (t u) P) a)).symm }

instance target_additive : (functor t).Additive := by
  let := (actionAdjunction t).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

variable (k : Type*) [Field k] [Linear k C] [Linear k M]

instance target_linear [(actionRight C m).Linear k] : (functor t).Linear k where
  map_smul {X Y} f r := by
    apply (actingHomEquiv (t Y) (H X)).injective
    have evalR (u : H X ⟶ H Y) : actingHomEquiv (t Y) (H X) u =
        (actionRight C m).map u ≫ (t Y).eval := (t Y).homEquiv_eq _
    rw [evalR, evalR]
    change (functor t).map (r • f) ⊵ₗ m ≫ (t Y).eval = _
    rw [functor_map_eval, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
    exact congrArg (r • ·) (functor_map_eval t f).symm

end ModuleInternalHom

variable (k : Type*) [Field k] [Linear k C] [Linear k M] [Linear k N]
  [RightRigidCategory C] [LinearModuleCategory C M k] [LinearModuleCategory C N k]
variable {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))

include h in
/-- The exactness criterion of EGNO 7.9.7(2) extends to a multitensor category
when the action at some target object is faithful. -/
theorem exactAction_of_moduleFunctors_exact (n : N) [(actionRight C n).Faithful]
    (e : ∀ (F : ModuleFunctor C M N) [F.toFunctor.Additive] [F.toFunctor.Linear k]
      (S : ShortComplex M), S.ShortExact → (S.map F.toFunctor).ShortExact) :
    IsExactModuleAction C M := by
  apply ModuleInternalHom.exactAction_of_internalHom_exact h
  intro m S hs
  let F := ModuleInternalHom.moduleFunctor (h m)
  let G := actionRightModuleFunctor (C := C) n
  let FG := F.comp G
  let : (actionRight C n).Additive := Functor.additive_of_preserves_binary_products _
  let : FG.toFunctor.Additive := by
    change (ModuleInternalHom.functor (h m) ⋙ actionRight C n).Additive
    infer_instance
  let : FG.toFunctor.Linear k := by
    change (ModuleInternalHom.functor (h m) ⋙ actionRight C n).Linear k
    infer_instance
  exact ShortExact.reflects_shortExact_of_faithful (actionRight C n) (e FG S hs)

include h in
/-- Evaluating on a nonzero target object gives the criterion over a simple unit. -/
theorem exactAction_of_moduleFunctors_exact_simpleUnit [Simple (𝟙_ C)] [MonoidalPreadditive C]
    (n : N) (hn : ¬ IsZero n)
    (e : ∀ (F : ModuleFunctor C M N) [F.toFunctor.Additive] [F.toFunctor.Linear k]
      (S : ShortComplex M), S.ShortExact → (S.map F.toFunctor).ShortExact) :
    IsExactModuleAction C M := by
  let : (actionRight C n).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionRight C n).Faithful := faithful_of_detects_zero (actionRight C n)
    (actionRight_detects_zero (C := C) n hn)
  exact exactAction_of_moduleFunctors_exact k h n e

omit [RightRigidCategory C] in
/-- In §7.9 the internal Hom exists for a finite acting category. -/
theorem ModuleInternalHom.exists_rep [FiniteAbelianCategory k C] (m u : M) :
    ∃ T : C, Nonempty (ModuleInternalHom C m u T) := by
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  exact FiniteRightAdjoint.representable k (actionRight C m) u

section TensorCategory

variable [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C]

omit [RightRigidCategory C] in
/-- EGNO 7.9.7(2), with the tensor-category hypothesis of the November 2026
errata (p. 6). Finiteness of C supplies the representing internal Homs. -/
theorem TensorCategory.exactAction_of_moduleFunctors_exact [FiniteAbelianCategory k C] (n : N) (hn : ¬ IsZero n)
    (e : ∀ (F : ModuleFunctor C M N) [F.toFunctor.Additive] [F.toFunctor.Linear k]
      (S : ShortComplex M), S.ShortExact → (S.map F.toFunctor).ShortExact) :
    IsExactModuleAction C M := by
  choose H rep using fun (m u : M) => ModuleInternalHom.exists_rep (C := C) k m u
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  exact exactAction_of_moduleFunctors_exact_simpleUnit k (fun m u => (rep m u).some) n hn e

end TensorCategory

omit [Abelian C] [Abelian M] [Abelian N] [RightRigidCategory C] in
/-- Module functors vanish across disjoint supports. This is the obstruction to
7.9.7(2) for general multitensor categories: one summand of the unit can act
as the identity on the source and as zero on the target. -/
theorem moduleFunctor_isZero_of_disjoint_support (X : C)
    (source : ∀ m : M, Nonempty (X ⊙ₗ m ≅ m)) (target : ∀ n : N, IsZero (X ⊙ₗ n))
    (F : ModuleFunctor C M N) (m : M) : IsZero (F.toFunctor.obj m) := by
  obtain ⟨i⟩ := source m
  exact (target _).of_iso
    ((F.toFunctor.mapIso i).symm ≪≫ (Functor.LeftLinear.μₗIso F.toFunctor X m).symm)

omit [Abelian C] [RightRigidCategory C] in
/-- In this situation every additive module functor sends even an arbitrary short
complex to a short exact sequence of zero objects. -/
theorem moduleFunctor_shortExact_of_disjoint_support (X : C)
    (source : ∀ m : M, Nonempty (X ⊙ₗ m ≅ m)) (target : ∀ n : N, IsZero (X ⊙ₗ n))
    (F : ModuleFunctor C M N) [F.toFunctor.Additive] (S : ShortComplex M) :
    (S.map F.toFunctor).ShortExact := by
  let z := moduleFunctor_isZero_of_disjoint_support X source target F
  apply ShortComplex.ShortExact.mk'
  · exact ShortComplex.exact_of_isZero_X₂ _ (z _)
  · exact (z S.X₁).mono _
  · exact (z S.X₃).epi _

end CatLib
