/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 10:48:33 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents
public import CatLib.FusionCategory.Grading.TensorRelation

/-! # Pulling a grading back along a functor preserving simples -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)
variable {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k] [F.Faithful]
    (label : SimpleClass D → SimpleClass C) (liftIso : ∀ i : SimpleClass D, F.obj i.rep ≅ (label i).rep)

/-- A tensor functor taking simple objects to labelled simples pulls back any
grading, even when its map on simple classes is many-to-one. -/
def pullback : FusionGrading k D G where
  degree a := γ.degree (label a)
  mul_degree a b c hc := by
    obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff k a b c).mp hc
    let e := Functor.Monoidal.μIso F a.rep b.rep
    let u := (liftIso c).inv ≫ F.map f ≫ e.inv ≫ ((liftIso a).hom ⊗ₘ (liftIso b).hom)
    have nu : u ≠ 0 := by
      intro z
      have q : F.map f = 0 := by
        apply (cancel_epi (liftIso c).inv).mp
        apply (cancel_mono (e.inv ≫ ((liftIso a).hom ⊗ₘ (liftIso b).hom))).mp
        simpa [u, Category.assoc] using z
      exact hf (F.map_injective (q.trans (F.map_zero _ _).symm))
    exact γ.tensor_support ((γ.component_simple_rep _ _).mpr rfl)
      ((γ.component_simple_rep _ _).mpr rfl) (label c) ⟨u,nu⟩

end CatLib.FusionGrading
