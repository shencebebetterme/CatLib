/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:31:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Characters
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # From relative Serre duality to internal traces -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

open FusionCenter


open ModuleInternalHom
attribute [local instance] additiveRight
variable {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    {S : M ⥤ M} (s : ∀ m n, (H m n)ᘁ ≅ H n (S.obj m))

/-- The Hom-space comparison in §5.2, using (5.2) and the two unitors. -/
def serreDuality (m n : M) : (n ⟶ S.obj m) ≃ₗ[k] (H m n ⟶ 𝟙_ C) :=
  (Linear.homCongr k (λₗ[C] n).symm (Iso.refl _)).trans <|
    (actingHomLinearEquiv k (h n (S.obj m)) (𝟙_ C)).symm.trans <|
    (Linear.homCongr k (Iso.refl _) ((s m n).symm ≪≫ (λ_ _).symm)).trans <|
    (tensorRightHomLinearEquiv k (𝟙_ C) (H m n) ((H m n)ᘁ) (𝟙_ C)).symm.trans
      (Linear.homCongr k (λ_ _) (Iso.refl _))

/-- Evaluate the pairing with a generalized element of the internal Hom. -/
def pair {m n : M} (u : n ⟶ S.obj m) (T : C) :
    (T ⊙ₗ m ⟶ n) →ₗ[k] (T ⟶ 𝟙_ C) :=
  (Linear.rightComp k T (serreDuality h s m n u)).comp
    (actingHomLinearEquiv k (h m n) T).symm.toLinearMap

theorem pair_natural {m n : M} (u : n ⟶ S.obj m) {T U : C} (f : T ⟶ U) (g : U ⊙ₗ m ⟶ n) :
    f ≫ pair h s u U g = pair h s u T (f ⊵ₗ m ≫ g) := by
  let E := actingHomLinearEquiv k (h m n)
  have e : f ≫ (E U).symm g = (E T).symm (f ⊵ₗ m ≫ g) := by
    apply (E T).injective
    rw [LinearEquiv.apply_symm_apply]
    change (f ≫ (E U).symm g) ⊵ₗ m ≫ (h m n).eval = _
    rw [comp_actionHomLeft, assoc]
    exact congrArg (f ⊵ₗ m ≫ ·) ((E U).apply_symm_apply g)
  exact (assoc f ((E U).symm g) (serreDuality h s m n u)).symm.trans
    (congrArg (· ≫ serreDuality h s m n u) e)

theorem pair_eval {m n : M} (u : n ⟶ S.obj m) :
    pair h s u _ (h m n).eval = serreDuality h s m n u := by
  let E := actingHomLinearEquiv k (h m n) (H m n)
  have e : E (𝟙 _) = (h m n).eval := by
    change (𝟙 _) ⊵ₗ m ≫ _ = _
    rw [id_actionHomLeft,id_comp]
  change E.symm _ ≫ _ = _
  rw [← e,LinearEquiv.symm_apply_apply,id_comp]

/-- Naturality of the relative Serre pairing in its two module variables,
tested on arbitrary generalized elements. -/
structure SerreNaturality : Prop where
  post {m n l : M} (u : l ⟶ S.obj m) (f : n ⟶ l) {T : C} (g : T ⊙ₗ m ⟶ n) :
    pair h s u T (g ≫ f) = pair h s (f ≫ u) T g
  pre {m n l : M} (u : l ⟶ S.obj m) (f : m ⟶ n) {T : C} (g : T ⊙ₗ n ⟶ l) :
    pair h s (u ≫ S.map f) T g = pair h s u T ((actionLeft M T).map f ≫ g)

variable (hn : SerreNaturality h s) (j : 𝟭 M ≅ S)

/-- The trace of a trivialization of the relative Serre functor is cyclic
and nondegenerate. This does not yet need pivotality of the base. -/
def serreTrace : InternalTrace k C M where
  tr m T := pair h s (j.hom.app m) T
  natural f m g := pair_natural h s _ f g
  cyclic {m n} u {T} g := by
    erw [hn.post]
    have e : u ≫ j.hom.app n = j.hom.app m ≫ S.map u := j.hom.naturality u
    erw [e, hn.pre]
  separates {m n} u hu := by
    refine ⟨H n m,(h n m).eval,?_⟩
    erw [hn.post,pair_eval]
    exact (map_ne_zero_iff _ (serreDuality h s n m).injective).mpr
      (fun e => hu ((cancel_mono (j.hom.app n)).mp (e.trans (zero_comp ..).symm)))

/-- The twisted lineator of (5.3) in paired form. Its compatibility with
the relative Serre isomorphism is expressed by moving a tensor factor
between the two inputs to the pairing. -/
structure SerreLineator (p : PivotalStructure C) where
  iso (X : C) (m : M) : (doubleDual C).obj X ⊙ₗ S.obj m ≅ S.obj (X ⊙ₗ m)
  pairing (X T U : C) (m n : M) (u : n ⟶ S.obj m)
      (b : T ⊗ X ⟶ X ⊗ U) (g : U ⊙ₗ m ⟶ n) :
    pair h s (m := X ⊙ₗ m) (n := X ⊙ₗ n)
      (X ⊴ₗ u ≫ p.iso.hom.app X ⊵ₗ S.obj m ≫ (iso X m).hom) T
      ((αₗ T X m).inv ≫ b ⊵ₗ m ≫ (αₗ X U m).hom ≫ X ⊴ₗ g) =
    closeStrand (η_ X (Xᘁ)) (pivotalCap p X) (b ≫ X ◁ pair h s u U g ≫ (ρ_ X).hom)

variable {p : PivotalStructure C} (l : SerreLineator h s p)

/-- Equation (5.4). -/
def IsPivotal : Prop := ∀ (X : C) (m : M),
  j.hom.app (X ⊙ₗ m) = X ⊴ₗ j.hom.app m ≫ p.iso.hom.app X ⊵ₗ S.obj m ≫ (l.iso X m).hom

theorem compatible_of_pivotal (hj : IsPivotal h s j l) :
    (serreTrace h s hn j).Compatible p := by
  intro X T U m b g
  have e := l.pairing X T U m m (j.hom.app m) b g
  erw [← hj X m] at e
  exact e

variable [FiniteAbelianCategory k M]

/-- Formula (5.6), expressed using the original relative Serre duality. -/
theorem serre_character (m : M) :
    (serreTrace h s hn j).character m = projection h (adj k C M) (identity k C M) m ≫
      serreDuality h s m m (j.hom.app m) := by
  rw [InternalTrace.eq_projection _ h]
  exact congrArg (_ ≫ ·) (pair_eval h s (j.hom.app m))

end CatLib.ActionEnd
