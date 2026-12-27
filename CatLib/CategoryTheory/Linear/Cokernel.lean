/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Linear.Exact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.LeftExact

/-! # Right exact linear functors and pointwise cokernels

Evaluating a bifunctor on a cokernel in the second variable preserves
right exactness and linearity in the first. This criterion applies both
to ordinary and to balanced Deligne products.
-/

@[expose] public section
namespace CatLib.TensorCategory
open CategoryTheory CategoryTheory.Limits

universe w v u z

section Cokernel

variable {k : Type w} [Field k]
variable {J : Type u} [Category.{v} J] [Preadditive J] [Linear k J]
variable {L : Type z} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Let `φ : F₁ ⟶ F₀` be a natural transformation between right exact linear functors
between linear abelian categories and let `ψ : F₀ ⟶ F` be a natural transformation whose
component at every object is a cokernel of the component of `φ`. Then `F` is right exact
linear. -/
theorem isRightExactLinear_of_cokernel
    (hJ : ∃ a : Abelian J, a.toPreadditive = ‹Preadditive J›)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {F₁ F₀ F : J ⥤ L}
    (φ : F₁ ⟶ F₀) (ψ : F₀ ⟶ F) (w : ∀ j, φ.app j ≫ ψ.app j = 0)
    (hc : ∀ j, Nonempty (IsColimit (CokernelCofork.ofπ (ψ.app j) (w j))))
    (h₁ : IsRightExactLinear k F₁) (h₀ : IsRightExactLinear k F₀) :
    IsRightExactLinear k F := by
  obtain ⟨aJ, haJ⟩ := hJ
  subst haJ
  obtain ⟨aL, haL⟩ := hL
  subst haL
  obtain ⟨h₁a, -, h₁c⟩ := h₁
  obtain ⟨h₀a, h₀l, h₀c⟩ := h₀
  have hepi : ∀ j, Epi (ψ.app j) := fun j => epi_of_isColimit_cofork (hc j).some
  have hadd : F.Additive := ⟨fun {j j'} {f g} => by
    rw [← cancel_epi (ψ.app j), Preadditive.comp_add, ← ψ.naturality, ← ψ.naturality,
      ← ψ.naturality, F₀.map_add, Preadditive.add_comp]⟩
  have hlin : F.Linear k := ⟨fun {j j'} f r => by
    rw [← cancel_epi (ψ.app j), Linear.comp_smul, ← ψ.naturality, ← ψ.naturality,
      F₀.map_smul, Linear.smul_comp]⟩
  refine ⟨hadd, hlin, ?_⟩
  have hcok : ∀ {X Y : J} (u : X ⟶ Y), PreservesColimit (parallelPair u 0) F := by
    intro X Y u
    refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel u) ?_
    refine (isColimitMapCoconeCoforkEquiv' F (cokernel.condition u)).symm ?_
    have c₀ : IsColimit (CokernelCofork.ofπ (F₀.map (cokernel.π u))
        (by rw [← F₀.map_comp, cokernel.condition, F₀.map_zero])) :=
      isColimitMapCoconeCoforkEquiv' F₀ (cokernel.condition u)
        (isColimitOfPreserves F₀ (cokernelIsCokernel u))
    have e₁ : Epi (F₁.map (cokernel.π u)) := inferInstance
    have e₀ : Epi (F₀.map (cokernel.π u)) := inferInstance
    have eF : Epi (F.map (cokernel.π u)) := by
      have : Epi (ψ.app Y ≫ F.map (cokernel.π u)) := by
        rw [← ψ.naturality]
        exact epi_comp _ _
      exact epi_of_epi (ψ.app Y) _
    have key : ∀ {W : L} (g : F.obj Y ⟶ W), F.map u ≫ g = 0 →
        ∃ d : F.obj (cokernel u) ⟶ W, F.map (cokernel.π u) ≫ d = g := by
      intro W g hg
      have h1 : F₀.map u ≫ ψ.app Y ≫ g = 0 := by
        rw [← Category.assoc, ψ.naturality, Category.assoc, hg, comp_zero]
      let g' : F₀.obj (cokernel u) ⟶ W := c₀.desc (CokernelCofork.ofπ (ψ.app Y ≫ g) h1)
      have hg' : F₀.map (cokernel.π u) ≫ g' = ψ.app Y ≫ g :=
        c₀.fac (CokernelCofork.ofπ (ψ.app Y ≫ g) h1) WalkingParallelPair.one
      have h2 : φ.app (cokernel u) ≫ g' = 0 := by
        rw [← cancel_epi (F₁.map (cokernel.π u)), ← Category.assoc, φ.naturality,
          Category.assoc, hg', ← Category.assoc, w, zero_comp, comp_zero]
      let g'' : F.obj (cokernel u) ⟶ W := (hc (cokernel u)).some.desc (CokernelCofork.ofπ g' h2)
      have hg'' : ψ.app (cokernel u) ≫ g'' = g' :=
        (hc (cokernel u)).some.fac (CokernelCofork.ofπ g' h2) WalkingParallelPair.one
      refine ⟨g'', ?_⟩
      rw [← cancel_epi (ψ.app Y), ← Category.assoc, ← ψ.naturality, Category.assoc, hg'', hg']
    exact CokernelCofork.IsColimit.ofπ _ _ (fun g hg => (key g hg).choose)
      (fun g hg => (key g hg).choose_spec)
      (fun g hg m hm => by
        rw [← cancel_epi (F.map (cokernel.π u)), hm, (key g hg).choose_spec])
  exact Functor.preservesFiniteColimits_of_preservesCokernels F


/-- If a functor is right exact in the second variable, the objects at which
it is right exact in the first variable are closed under cokernels. -/
theorem isRightExactLinear_flip_of_cokernel
    {P : Type*} [Category* P] [Preadditive P] [Linear k P]
    (hJ : ∃ a : Abelian J, a.toPreadditive = ‹Preadditive J›)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    (G : J ⥤ P ⥤ L) (hG : ∀ j, IsRightExactLinear k (G.obj j))
    {p₁ p₀ p : P} (f : p₁ ⟶ p₀) (π : p₀ ⟶ p) (w : f ≫ π = 0)
    (hc : IsColimit (CokernelCofork.ofπ π w))
    (h₁ : IsRightExactLinear k (G.flip.obj p₁))
    (h₀ : IsRightExactLinear k (G.flip.obj p₀)) : IsRightExactLinear k (G.flip.obj p) := by
  obtain ⟨aL, haL⟩ := hL
  subst haL
  have hw : ∀ j, (G.flip.map f).app j ≫ (G.flip.map π).app j = 0 := fun j => by
    have := (hG j).1
    change (G.obj j).map f ≫ (G.obj j).map π = 0
    rw [← Functor.map_comp, w, Functor.map_zero]
  refine isRightExactLinear_of_cokernel hJ ⟨aL, rfl⟩ (G.flip.map f) (G.flip.map π) hw (fun j => ?_)
    h₁ h₀
  have := (hG j).1
  have := (hG j).2.2
  exact ⟨(CokernelCofork.ofπ π w).mapIsColimit hc (G.obj j)⟩

end Cokernel
end CatLib.TensorCategory
