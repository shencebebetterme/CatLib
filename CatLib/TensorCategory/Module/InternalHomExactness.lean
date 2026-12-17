/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomModuleFunctor
public import CatLib.TensorCategory.Module.ExactActionProjectives

/-! # Exactness of the internal Hom (§7.9.6) -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Opposite
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [EnoughProjectives C]

/-- Short exactness can be tested on maps from projectives. -/
theorem shortExact_of_projective_homs (S : ShortComplex C)
    (left : ∀ (P : C) [Projective P] (a b : P ⟶ S.X₁), a ≫ S.f = b ≫ S.f → a = b)
    (middle : ∀ (P : C) [Projective P] (a : P ⟶ S.X₂), a ≫ S.g = 0 → ∃ b, b ≫ S.f = a)
    (right : ∀ (P : C) [Projective P] (a : P ⟶ S.X₃), ∃ b, b ≫ S.g = a) : S.ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · apply S.exact_iff_epi_kernel_lift.mpr
    let p := Projective.π (kernel S.g)
    obtain ⟨b, hb⟩ := middle _ (p ≫ kernel.ι S.g) (by simp)
    have fac : b ≫ kernel.lift S.g S.f S.zero = p := by
      apply (cancel_mono (kernel.ι S.g)).1
      simpa using hb
    have : Epi (b ≫ kernel.lift S.g S.f S.zero) := fac ▸ (inferInstanceAs (Epi (Projective.π _)))
    exact epi_of_epi b _
  · constructor
    intro W a b eq
    apply (cancel_epi (Projective.π W)).1
    exact left _ _ _ (by simpa [Category.assoc] using congrArg (Projective.π W ≫ ·) eq)
  · obtain ⟨b, hb⟩ := right _ (Projective.π S.X₃)
    have : Epi (b ≫ S.g) := hb ▸ (inferInstanceAs (Epi (Projective.π _)))
    exact epi_of_epi b _

namespace ModuleInternalHom

variable [MonoidalCategory C] {M : Type*} [Category* M] [Abelian M] [MonoidalLeftAction C M]

/-- The representing equivalence with the module morphism type displayed explicitly. -/
def actingHomEquiv {u v : M} {U : C} (a : ModuleInternalHom C u v U) (P : C) :
    (P ⟶ U) ≃ (P ⊙ₗ u ⟶ v) := a.homEquiv

omit [Abelian C] [EnoughProjectives C] [Abelian M] in
private theorem actingHomEquiv_apply {u v : M} {U P : C} (a : ModuleInternalHom C u v U)
    (t : P ⟶ U) : actingHomEquiv a P t = t ⊵ₗ u ≫ a.eval := a.homEquiv_eq t

/-- Precomposition in the module variable, characterized by evaluation. -/
def precompose {u v n : M} {U V : C} (a : ModuleInternalHom C u n U)
    (b : ModuleInternalHom C v n V) (f : u ⟶ v) : V ⟶ U :=
  (actingHomEquiv a _).symm (V ⊴ₗ f ≫ b.eval)

omit [Abelian C] [EnoughProjectives C] [Abelian M] in
theorem homEquiv_precompose {u v n : M} {U V P : C} (a : ModuleInternalHom C u n U)
    (b : ModuleInternalHom C v n V) (f : u ⟶ v) (t : P ⟶ V) :
    actingHomEquiv a P (t ≫ precompose a b f) = P ⊴ₗ f ≫ actingHomEquiv b P t := by
  rw [actingHomEquiv_apply, actingHomEquiv_apply, comp_actionHomLeft, Category.assoc,
    ← actingHomEquiv_apply]
  change _ ≫ actingHomEquiv a _ ((actingHomEquiv a _).symm _) = _
  rw [Equiv.apply_symm_apply, action_exchange_assoc]

variable {n : M} {H : M → C} (h : ∀ m, ModuleInternalHom C m n (H m))

/-- Functoriality in the contravariant source. -/
def sourceFunctor : Mᵒᵖ ⥤ C where
  obj u := H u.unop
  map f := precompose (h _) (h _) f.unop
  map_id u := by
    change (actingHomEquiv (h u.unop) _).symm (_ ≫ _) = _
    apply (actingHomEquiv (h u.unop) _).injective
    rw [Equiv.apply_symm_apply, actingHomEquiv_apply]
    simp
  map_comp {u v w} f g := by
    apply (actingHomEquiv (h w.unop) _).injective
    rw [homEquiv_precompose]
    change actingHomEquiv (h w.unop) _ ((actingHomEquiv (h w.unop) _).symm _) =
      _ ≫ actingHomEquiv (h v.unop) _ ((actingHomEquiv (h v.unop) _).symm _)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [actionHomRight_comp]

variable [∀ m : M, (actionRight C m).PreservesZeroMorphisms]
  [∀ X : C, (actionLeft M X).PreservesZeroMorphisms]

omit [EnoughProjectives C] [∀ m : M, (actionRight C m).PreservesZeroMorphisms]
  [∀ (X : C), (actionLeft M X).PreservesZeroMorphisms] in
/-- The zero element of the internal Hom evaluates to the zero morphism. -/
theorem homEquiv_zero {u v : M} {U P : C} [(actionRight C u).PreservesZeroMorphisms]
    (a : ModuleInternalHom C u v U) :
    actingHomEquiv a P (0 : P ⟶ U) = (0 : P ⊙ₗ u ⟶ v) := by
  rw [actingHomEquiv_apply]
  change (actionRight C u).map (0 : P ⟶ U) ≫ _ = _
  rw [Functor.map_zero, zero_comp]

instance sourceFunctor_preservesZero : (sourceFunctor h).PreservesZeroMorphisms where
  map_zero X Y := by
    apply (actingHomEquiv (h _) _).injective
    rw [homEquiv_zero]
    change (actingHomEquiv (h _) _) ((actingHomEquiv (h _) _).symm _) = _
    rw [Equiv.apply_symm_apply]
    change (actionLeft M _).map (0 : Y.unop ⟶ X.unop) ≫ _ = _
    rw [Functor.map_zero, zero_comp]

variable [RigidCategory C]

/-- EGNO 7.9.6, contravariant variable. Acting by a projective splits the given
sequence, and its split exact Hom sequence tests exactness of internal Hom. -/
theorem shortExact_source (exactM : IsExactModuleAction C M) (S : ShortComplex M) (hs : S.ShortExact) :
    (S.op.map (sourceFunctor h)).ShortExact := by
  apply shortExact_of_projective_homs
  · intro P hp a b e
    have := (actionLeft_exact (M := M) P).2
    have := hs.epi_g
    apply (actingHomEquiv (h _) _).injective
    apply (cancel_epi ((actionLeft M P).map S.g)).1
    exact ((homEquiv_precompose (h _) (h _) S.g a).symm.trans
      ((congrArg (actingHomEquiv (h _) _) e).trans (homEquiv_precompose (h _) (h _) S.g b)))
  · intro P hp a e
    let F := actionLeft M P
    let s := S.map F
    let := (actionLeft_exact (M := M) P).1
    let := (actionLeft_exact (M := M) P).2
    let : Projective s.X₃ := exactM P hp S.X₃
    let sp := (hs.map_of_exact F).splittingOfProjective
    let t := (actingHomEquiv (h S.X₂) _) a
    have z : s.f ≫ t = 0 := (homEquiv_precompose (h _) (h _) S.f a).symm.trans
      ((congrArg (actingHomEquiv (h _) _) e).trans (homEquiv_zero _))
    refine ⟨(actingHomEquiv (h S.X₃) _).symm (sp.s ≫ t), (actingHomEquiv (h _) _).injective ?_⟩
    change actingHomEquiv (h S.X₂) P (_ ≫ precompose (h S.X₂) (h S.X₃) S.g) = t
    rw [homEquiv_precompose, Equiv.apply_symm_apply]
    change F.map S.f ≫ t = 0 at z
    have w := congrArg (· ≫ t) sp.id
    change F.map S.g ≫ sp.s ≫ t = t
    simpa [Category.assoc, Preadditive.add_comp, z] using w
  · intro P hp a
    let sp := projectiveActionSplitMono exactM P S.f (mf := hs.mono_f)
    refine ⟨(actingHomEquiv (h S.X₂) P).symm (sp.retraction ≫ (actingHomEquiv (h S.X₁) P) a), (actingHomEquiv (h _) _).injective ?_⟩
    change actingHomEquiv (h S.X₁) P (_ ≫ precompose (h S.X₁) (h S.X₂) S.f) = actingHomEquiv (h S.X₁) P a
    rw [homEquiv_precompose, Equiv.apply_symm_apply, ← Category.assoc]
    change ((actionLeft M P).map S.f ≫ sp.retraction) ≫ _ = _
    rw [sp.id, Category.id_comp]

variable {m : M} {T : M → C} (t : ∀ n, ModuleInternalHom C m n (T n))

omit [Abelian C] [EnoughProjectives C] [Abelian M] [RigidCategory C]
  [∀ n : M, (actionRight C n).PreservesZeroMorphisms]
  [∀ X : C, (actionLeft M X).PreservesZeroMorphisms] in
theorem homEquiv_postcompose {u v : M} (f : u ⟶ v) {P : C} (a : P ⟶ T u) :
    actingHomEquiv (t v) P (a ≫ (functor t).map f) = actingHomEquiv (t u) P a ≫ f := by
  simp only [actingHomEquiv_apply, comp_actionHomLeft, Category.assoc, functor_map_eval]

instance target_preservesZero : (functor t).PreservesZeroMorphisms where
  map_zero X Y := by
    apply (actingHomEquiv (t Y) (T X)).injective
    rw [homEquiv_zero]
    change actingHomEquiv (t Y) _ ((actingHomEquiv (t Y) _).symm _) = _
    rw [Equiv.apply_symm_apply, comp_zero]

omit [RigidCategory C] [∀ X : C, (actionLeft M X).PreservesZeroMorphisms] in
/-- EGNO 7.9.6, covariant variable. Representability identifies each projective
Hom test with a test by the projective object acting on the given source. -/
theorem shortExact_target (exactM : IsExactModuleAction C M) (S : ShortComplex M) (hs : S.ShortExact) :
    (S.map (functor t)).ShortExact := by
  apply shortExact_of_projective_homs
  · intro P hp a b e
    let := hs.mono_f
    apply (actingHomEquiv (t S.X₁) P).injective
    apply (cancel_mono S.f).1
    exact (homEquiv_postcompose t S.f a).symm.trans
      ((congrArg (actingHomEquiv (t S.X₂) P) e).trans (homEquiv_postcompose t S.f b))
  · intro P hp a e
    let : Projective (P ⊙ₗ m) := exactM P hp m
    let q := actingHomEquiv (t S.X₂) P a
    have z : q ≫ S.g = 0 := (homEquiv_postcompose t S.g a).symm.trans
      ((congrArg (actingHomEquiv (t S.X₃) P) e).trans (homEquiv_zero _))
    refine ⟨(actingHomEquiv (t S.X₁) P).symm (hs.exact.liftFromProjective q z),
      (actingHomEquiv (t S.X₂) P).injective ?_⟩
    change actingHomEquiv (t S.X₂) P (_ ≫ (functor t).map S.f) = q
    rw [homEquiv_postcompose, Equiv.apply_symm_apply, hs.exact.liftFromProjective_comp]
  · intro P hp a
    let := hs.epi_g
    let : Projective (P ⊙ₗ m) := exactM P hp m
    let q := actingHomEquiv (t S.X₃) P a
    refine ⟨(actingHomEquiv (t S.X₂) P).symm (Projective.factorThru q S.g),
      (actingHomEquiv (t S.X₃) P).injective ?_⟩
    change actingHomEquiv (t S.X₃) P (_ ≫ (functor t).map S.g) = q
    rw [homEquiv_postcompose, Equiv.apply_symm_apply, Projective.factorThru_comp]

end ModuleInternalHom

end CatLib
