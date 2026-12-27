/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:35:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.FusionCategory.FusionMultiplicity.Extract
public import CatLib.FusionCategory.FusionMultiplicity.Gauge
public import CatLib.FusionCategory.FusionMultiplicity.Presentation

/-! # From the extracted associator to a recoupling category

A matrix identity on simple lines gives the associativity square of the
tensor comparison on arbitrary graded spaces.
-/

@[expose] public section

universe z
noncomputable section

open CategoryTheory CatLib.FusionChannels
namespace CatLib.FusionMultiplicity.Rules.Presentation

variable {I k : Type z} [Fintype I] [DecidableEq I] [Field k] {N : Rules I Unit}
    {C : Type*} [Category.{z} C] [FusionCategory k C] (P : N.Presentation k C)
    (D : N.Recoupling k) (u : I → I → I → kˣ)

open CatLib.FusionMultiplicity.Rules.Recoupling

/-- The associator on graded spaces obtained by conjugating that of `C`
with the comparisons on pairs of objects. -/
def constraints : N.Associativity k where
  iso := P.associator
  naturality := P.associator_naturality
  pentagon := P.pentagon

/-- Rescale by `u` on the channel `a ⊗ b → c`. If the rescaled simple
coefficients agree with `D`, this commutes with reassociation on all objects. -/
theorem gauge_assoc
    (eq : ∀ a b c d x y, D.F a b c d (x, (), ()) (y, (), ()) =
      CatLib.Recoupling.gaugeTransform u P.constraints.symbol a b c d x y)
    (X Y Z : GradedVec k I) :
    N.tensorHom (gaugeMap N u X Y) (𝟙 Z) ≫ gaugeMap N u (N.tensor X Y) Z ≫
      (P.associator X Y Z).hom =
    assocHom D X Y Z ≫ N.tensorHom (𝟙 X) (gaugeMap N u Y Z) ≫
      gaugeMap N u X (N.tensor Y Z) := by
  have rescale (a b c d x y : I) :
      D.F a b c d (x, (), ()) (y, (), ()) * ((u b c y : k) * (u a y d : k)) =
        ((u a b x : k) * (u x c d : k)) * P.constraints.symbol a b c d x y := by
    rw [eq, CatLib.Recoupling.gaugeTransform, mul_right_comm, ← Units.val_mul, ← Units.val_mul,
      inv_mul_cancel_right, Units.val_mul]
  apply N.leftTriple_hom_ext
  intro a b c d t i j x y z
  cases i
  cases j
  change component (_ ≫ _ ≫ (P.constraints.iso X Y Z).hom) d _ = _
  simp only [component_comp, tensorHom_pure, component_id, gaugeMap_pure, LinearMap.map_smul,
    LinearMap.smul_apply, assocHom_pure, P.constraints.on_pure, map_sum, Finset.smul_sum,
    FusionMultiplicity.Path, Fintype.sum_prod_type, Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro q _
  simp only [← mul_smul]
  rw [rescale, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- If the extracted symbols are gauge equivalent to `D`, the given category
is linearly monoidally equivalent to the graded model `D.Space`. The tensorator
is the comparison on graded spaces followed by vertex rescaling. -/
theorem reconstructWithObjects
    (eq : ∀ a b c d x y, D.F a b c d (x, (), ()) (y, (), ()) =
      CatLib.Recoupling.gaugeTransform u P.constraints.symbol a b c d x y) :
    ∃ E : C ≌ D.Space, Nonempty E.functor.Monoidal ∧ E.functor.Linear k ∧
      ∀ X : D.Space, Nonempty (E.functor.obj (P.equivalence.functor.obj X) ≅ X) := by
  let := P.monoidalCategory
  let J : GradedVec k I ≌ D.Space := CategoryTheory.Equivalence.refl
  have hJ : Nonempty J.functor.Monoidal :=
    nonempty_monoidal_of_associativity J.functor (Iso.refl _) (gaugeTensor N u)
      (fun f g => gaugeMap_natural N u f g) (P.gauge_assoc D u eq)
  let := hJ.some
  let : J.functor.Linear k := (inferInstance : (𝟭 (GradedVec k I)).Linear k)
  let := P.linear
  let := P.monoidalFunctor
  let := P.equivalence.inverseMonoidal
  exact ⟨P.equivalence.symm.trans J, ⟨inferInstance⟩,
    (inferInstance : (P.equivalence.inverse ⋙ J.functor).Linear k),
    fun X => ⟨J.functor.mapIso (P.equivalence.unitIso.app X).symm⟩⟩

/-- Reconstruction without specifying the image of the presented objects. -/
theorem reconstruct
    (eq : ∀ a b c d x y, D.F a b c d (x, (), ()) (y, (), ()) =
      CatLib.Recoupling.gaugeTransform u P.constraints.symbol a b c d x y) :
    ∃ E : C ≌ D.Space, Nonempty E.functor.Monoidal ∧ E.functor.Linear k := by
  obtain ⟨E,m,l,_⟩ := P.reconstructWithObjects D u eq
  exact ⟨E,m,l⟩

end CatLib.FusionMultiplicity.Rules.Presentation
