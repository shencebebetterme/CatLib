/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The algebra of internal endomorphisms of a generator is separable when the dual category is
semisimple, and connected when the generator is simple.
-/
public import CatLib.FusionCategory.Ostrik.Lineator
public import CatLib.TensorCategory.Module.AlgebraObjects
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section
/-! # Separability and connectedness of the algebra of internal endomorphisms -/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace CatLib.TensorCategory.Ostrik

section Section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- The multiplication of the algebra of internal endomorphisms is the lineator followed by the
internal Hom of the evaluation. -/
theorem comp_eq_tau_comp_ihomMap_ev :
    InternalHom.comp (ih m) (ih m) (ih m) = tau ih (ih m).obj m ≫ ihomMap ih (ih m).ev := by
  apply (ih m).hom_ext_ev
  rw [InternalHom.comp_ev, comp_actionHomLeft, Category.assoc, ihomMap_ev, tau_ev_assoc]

/-- A section `σ` of the evaluation `Hom(m, m) ⊙ₗ m ⟶ m` which is compatible with the action of
`Hom(m, m)` gives a section of the multiplication of `Hom(m, m)` that commutes with the left and
the right multiplication, when the lineator at `(Hom(m, m), m)` is an isomorphism. -/
theorem exists_section_comp [IsIso (tau ih (ih m).obj m)]
    (σ : m ⟶ (ih m).obj ⊙ₗ m) (h₁ : σ ≫ (ih m).ev = 𝟙 m)
    (h₂ : (ih m).ev ≫ σ = (ih m).obj ⊴ₗ σ ≫ (αₗ (ih m).obj (ih m).obj m).inv ≫
      InternalHom.comp (ih m) (ih m) (ih m) ⊵ₗ m) :
    IsSeparableAlgebraObject (endMon ih).X := by
  have hμ := comp_eq_tau_comp_ihomMap_ev ih (m := m)
  let s := ihomMap ih σ ≫ inv (tau ih (ih m).obj m)
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · change InternalHom.comp (ih m) (ih m) (ih m) ≫ s =
      (ih m).obj ◁ s ≫ (α_ (ih m).obj (ih m).obj (ih m).obj).inv ≫
        InternalHom.comp (ih m) (ih m) (ih m) ▷ (ih m).obj
    dsimp only [s]
    symm
    have hassoc : tau ih ((ih m).obj ⊗ (ih m).obj) m =
        (α_ (ih m).obj (ih m).obj (ih m).obj).hom ≫ (ih m).obj ◁ tau ih (ih m).obj m ≫
          tau ih (ih m).obj ((ih m).obj ⊙ₗ m) ≫
            ihomMap ih (αₗ (ih m).obj (ih m).obj m).inv := by
      have h := tau_associativity ih (ih m).obj (ih m).obj m
      calc tau ih ((ih m).obj ⊗ (ih m).obj) m
          = tau ih ((ih m).obj ⊗ (ih m).obj) m ≫ ihomMap ih (αₗ (ih m).obj (ih m).obj m).hom ≫
              ihomMap ih (αₗ (ih m).obj (ih m).obj m).inv := by
            rw [← ihomMap_comp, Iso.hom_inv_id, ihomMap_id, Category.comp_id]
        _ = _ := by rw [reassoc_of% h]
    rw [← cancel_mono (tau ih (ih m).obj m)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [tau_naturality_left, hassoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_inv_hom'_assoc]
    rw [tau_naturality_right_assoc, ← ihomMap_comp, ← ihomMap_comp, ← h₂, ihomMap_comp, hμ,
      Category.assoc]
  · change InternalHom.comp (ih m) (ih m) (ih m) ≫ s =
      s ▷ (ih m).obj ≫ (α_ (ih m).obj (ih m).obj (ih m).obj).hom ≫
        (ih m).obj ◁ InternalHom.comp (ih m) (ih m) (ih m)
    dsimp only [s]
    symm
    have hr : inv (tau ih (ih m).obj m) ▷ (ih m).obj ≫
        (α_ (ih m).obj (ih m).obj (ih m).obj).hom ≫ (ih m).obj ◁ ract ih m =
        ract ih ((ih m).obj ⊙ₗ m) ≫ inv (tau ih (ih m).obj m) := by
      rw [← cancel_epi (tau ih (ih m).obj m ▷ (ih m).obj), ← cancel_mono (tau ih (ih m).obj m)]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hom_inv_whiskerRight'_assoc]
      exact (tau_ract ih (ih m).obj m).symm
    change _ ▷ _ ≫ _ ≫ _ ◁ ract ih m = ract ih m ≫ _
    rw [comp_whiskerRight, Category.assoc, hr, ract_ihomMap_assoc]
  · change s ≫ InternalHom.comp (ih m) (ih m) (ih m) = 𝟙 (ih m).obj
    dsimp only [s]
    rw [hμ, Category.assoc, IsIso.inv_hom_id_assoc, ← ihomMap_comp, h₁, ihomMap_id]

/-- The structure isomorphism `X ⊙ₗ (Hom(m, n) ⊙ₗ m) ≅ Hom(m, X ⊙ₗ n) ⊙ₗ m` of the functor
`n ↦ Hom(m, n) ⊙ₗ m`: the associativity constraint of the action followed by the lineator of the
internal Hom functor. -/
noncomputable def homActIso (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (X : C) (n : M) :
    X ⊙ₗ (ih n).obj ⊙ₗ m ≅ (ih (X ⊙ₗ n)).obj ⊙ₗ m :=
  (αₗ X (ih n).obj m).symm ≪≫
    (actionRight C m).mapIso (@asIso _ _ _ _ (tau ih X n) (hiso X n))

/-- The structure isomorphism is the associator of the action followed by the lineator. -/
theorem homActIso_hom (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (X : C) (n : M) :
    (homActIso ih hiso X n).hom = (αₗ X (ih n).obj m).inv ≫ tau ih X n ⊵ₗ m := rfl

/-- The structure isomorphism is natural in the acting object. -/
theorem homActIso_naturality_left (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) {X X' : C}
    (f : X ⟶ X') (n : M) :
    f ⊵ₗ ((ih n).obj ⊙ₗ m) ≫ (homActIso ih hiso X' n).hom =
      (homActIso ih hiso X n).hom ≫ ihomMap ih (f ⊵ₗ n) ⊵ₗ m := by
  rw [homActIso_hom, homActIso_hom, Category.assoc, ← comp_actionHomLeft,
    ← tau_naturality_left, comp_actionHomLeft, whiskerRight_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The structure isomorphism is natural in the object acted on. -/
theorem homActIso_naturality_right (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (X : C)
    {n n' : M} (g : n ⟶ n') :
    X ⊴ₗ (ihomMap ih g ⊵ₗ m) ≫ (homActIso ih hiso X n').hom =
      (homActIso ih hiso X n).hom ≫ ihomMap ih (X ⊴ₗ g) ⊵ₗ m := by
  rw [homActIso_hom, homActIso_hom, Category.assoc, ← comp_actionHomLeft,
    ← tau_naturality_right, comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The structure isomorphism is compatible with the associativity constraints. -/
theorem homActIso_associativity (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (X Y : C)
    (n : M) :
    (homActIso ih hiso (X ⊗ Y) n).hom ≫ ihomMap ih (αₗ X Y n).hom ⊵ₗ m =
      (αₗ X Y ((ih n).obj ⊙ₗ m)).hom ≫ X ⊴ₗ (homActIso ih hiso Y n).hom ≫
        (homActIso ih hiso X (Y ⊙ₗ n)).hom := by
  rw [homActIso_hom, homActIso_hom, homActIso_hom, Category.assoc, ← comp_actionHomLeft,
    tau_associativity, comp_actionHomLeft, comp_actionHomLeft, actionHomRight_comp,
    Category.assoc, Iso.inv_comp_eq, ← associator_actionHom_assoc,
    ← actionHomRight_comp_assoc, Iso.hom_inv_id, actionHomRight_id, Category.id_comp,
    whiskerLeft_actionHomLeft, Category.assoc, Category.assoc]

end Section

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

include k in
/-- The functor `X ↦ X ⊙ₗ m` is additive when the action is bilinear. -/
theorem actionRight_additive (m : M) : (actionRight C m).Additive :=
  ⟨fun {_ _} {f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩

end CatLib.TensorCategory.Ostrik
