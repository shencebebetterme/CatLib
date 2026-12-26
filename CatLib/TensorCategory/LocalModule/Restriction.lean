/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Condensation.Sequential
public import CatLib.TensorCategory.LocalModule.LaxLift

@[expose] public section
/-!
# Restriction of local modules along a morphism of algebras

A morphism of algebras `f : A ⟶ A'` in a braided monoidal category makes every local module over
`A'` a local module over `A`.

* `CatLib.LocalModules.restrictScalars f`: the functor.
* `CatLib.LocalModules.restrictScalarsBraided f`: when `f` is an isomorphism, the functor
  is a braided equivalence.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj

namespace CatLib.LocalModules
set_option backward.isDefEq.respectTransparency false
open CatLib.TensorCategory

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P] {A A' : P}
  [MonObj A] [MonObj A']

section Linear

variable [Preadditive P] [MonoidalPreadditive P] (f : A ⟶ A') [IsMonHom f]

instance restrictScalars_additive : (restrictScalars f).Additive where

instance restrictScalars_linear (k : Type w) [Semiring k] [Linear k P] [MonoidalLinear k P] :
    (restrictScalars f).Linear k where

end Linear

section Iso

variable (f : A ⟶ A') [IsMonHom f] [IsIso f]

instance restrictScalars_faithful : (restrictScalars f).Faithful where
  map_injective h := hom_ext (congrArg (fun f => f.hom.f) h)

instance restrictScalars_full : (restrictScalars f).Full where
  map_surjective {M N} g := by
    have hg := hom_comm g
    change (M.obj.A ◁ f ≫ M.obj.a) ≫ g.hom.f = g.hom.f ▷ A ≫ N.obj.A ◁ f ≫ N.obj.a at hg
    refine ⟨homMk g.hom.f ?_, rfl⟩
    rw [← cancel_epi (M.obj.A ◁ f), ← Category.assoc, hg, whisker_exchange_assoc]

instance restrictScalars_essSurj : (restrictScalars f).EssSurj where
  mem_essImage N :=
    have : IsMonHom (inv f) := inferInstanceAs (IsMonHom (asIso f).inv)
    ⟨(restrictScalars (inv f)).obj N, ⟨isoMk (Iso.refl N.obj.A) (by
      change (N.obj.A ◁ f ≫ N.obj.A ◁ inv f ≫ N.obj.a) ≫ 𝟙 N.obj.A = 𝟙 N.obj.A ▷ A ≫ N.obj.a
      simp)⟩⟩

instance restrictScalars_isEquivalence : (restrictScalars f).IsEquivalence where

variable [IsCommMonObj A] [IsCommMonObj A'] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The underlying object of the restriction of a local module is lax monoidal. -/
@[instance_reducible]
noncomputable def restrictScalarsForgetLaxMonoidal :
    (restrictScalars f ⋙ forget A).LaxMonoidal :=
  inferInstanceAs (forget A').LaxMonoidal

attribute [local instance] restrictScalarsForgetLaxMonoidal

omit [IsIso f] [IsCommMonObj A] in
theorem compTensor_restrictScalars (M N : LocalModules A') :
    compTensor (restrictScalars f) M N = tensorπ M N :=
  forget_tensorator A' M N

/-- Restriction along an isomorphism of algebras respects the tensor products of local modules. -/
theorem isLaxLift_restrictScalars : IsLaxLift (restrictScalars f) := by
  have hβ (N : LocalModules A') : (β_ A N.obj.A).hom ≫ ((restrictScalars f).obj N).obj.a =
      f ▷ N.obj.A ≫ (β_ A' N.obj.A).hom ≫ N.obj.a :=
    (BraidedCategory.braiding_naturality_left_assoc f N.obj.A N.obj.a).symm
  refine .mk (fun M N => ?_) (fun M N => ?_) (fun M N => ?_) ?_
  · rw [compTensor_restrictScalars]
    change (M.obj.A ◁ f ≫ M.obj.a) ▷ N.obj.A ≫ tensorπ M N =
      (α_ M.obj.A A N.obj.A).hom ≫ M.obj.A ◁ ((β_ A N.obj.A).hom ≫ ((restrictScalars f).obj N).obj.a) ≫ tensorπ M N
    rw [hβ, comp_whiskerRight, Category.assoc, tensorπ_condition,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
  · rw [compTensor_restrictScalars]
    change tensorπ M N ▷ A ≫ (M ⊗ N).obj.A ◁ f ≫ (M ⊗ N).obj.a =
      (α_ M.obj.A N.obj.A A).hom ≫ M.obj.A ◁ (N.obj.A ◁ f ≫ N.obj.a) ≫ tensorπ M N
    rw [← whisker_exchange_assoc, tensorπ_act]
    simp
  · have h : M.obj.a ▷ N.obj.A ≫ tensorπ ((restrictScalars f).obj M) ((restrictScalars f).obj N) =
        (α_ M.obj.A A' N.obj.A).hom ≫ M.obj.A ◁ ((β_ A' N.obj.A).hom ≫ N.obj.a) ≫
          tensorπ ((restrictScalars f).obj M) ((restrictScalars f).obj N) := by
      rw [← cancel_epi ((M.obj.A ◁ f) ▷ N.obj.A), ← comp_whiskerRight_assoc]
      refine (tensorπ_condition ((restrictScalars f).obj M) ((restrictScalars f).obj N)).trans ?_
      erw [hβ N, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
      rfl
    refine isIso_of_epi (tensorπ ((restrictScalars f).obj M) ((restrictScalars f).obj N)) (tensorπ M N)
      ?_ (tensorπ_desc _ h)
    rw [tensorπ_desc, compTensor_restrictScalars]
  · rw [unitHom]
    change IsIso ((λ_ A).inv ≫ Functor.LaxMonoidal.ε (forget A') ▷ A ≫ A' ◁ f ≫ μ[A'])
    rw [forget_ε]
    change IsIso ((λ_ A).inv ≫ η[A'] ▷ A ≫ A' ◁ f ≫ μ[A'])
    rw [← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    infer_instance

/-- Restriction along an isomorphism of algebras is braided. -/
@[instance_reducible]
noncomputable def restrictScalarsBraided : (restrictScalars f).Braided :=
  (isLaxLift_restrictScalars f).braided fun M N => by
    rw [compTensor_restrictScalars, compTensor_restrictScalars]
    exact tensorπ_braiding M N

end Iso

end CatLib.LocalModules
