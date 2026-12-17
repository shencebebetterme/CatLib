/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:02:12 +08:00
-/
module

public import CatLib.FusionCategory.Witt.InternalEndSeparability
public import CatLib.FusionCategory.Witt.Anisotropic
public import CatLib.FusionCategory.Dimension.Dominant
public import CatLib.FusionCategory.Center.CanonicalAlgebra

/-! # The algebra of a central tensor functor

For a braided functor `J : C ⥤ Z(B)` write `F = U J`. Its right adjoint
`R` gives the internal End `R(𝟙_B)` in `C`. This is a connected étale
algebra, even if the image of `F` does not generate all of `B`. If `C` is
completely anisotropic, the projection formula then makes `F` fully faithful.

See Davydov, Müger, Nikshych and Ostrik, *The Witt group of non-degenerate
braided fusion categories*, §§3 and 5.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

section Algebra
variable {C B : Type*} [Category* C] [Category* B] [MonoidalCategory C] [MonoidalCategory B]
  {F : C ⥤ B} [F.Monoidal] {R : B ⥤ C} (a : F ⊣ R)

/-- Multiplication on the internal End `R(𝟙)` transposes the product of the two
counits after applying the tensorator `F(A) ⊗ F(A) ≅ F(A ⊗ A)`. -/
@[reassoc] theorem inducedUnit_mul_counit :
    let A := (inducedUnitAlgebra a).X
    Functor.LaxMonoidal.μ F A A ≫ F.map μ[A] ≫ a.counit.app (𝟙_ B) =
      (a.counit.app (𝟙_ B) ⊗ₘ a.counit.app (𝟙_ B)) ≫ (λ_ (𝟙_ B)).hom := by
  let := leftAction F
  let A := (inducedUnitAlgebra a).X
  let e := a.counit.app (𝟙_ B)
  let h := unitInternalHom a (𝟙_ B)
  have t := ModuleInternalHom.composition_eval h h h
  rw [unitInternalHom_eval] at t
  change F.map μ[A] ▷ (𝟙_ B) ≫ (ρ_ (F.obj A)).hom ≫ e =
    (Functor.OplaxMonoidal.δ F A A ▷ (𝟙_ B) ≫ (α_ _ _ _).hom) ≫
      F.obj A ◁ ((ρ_ (F.obj A)).hom ≫ e) ≫ (ρ_ (F.obj A)).hom ≫ e at t
  rw [rightUnitor_naturality_assoc] at t
  apply (cancel_epi (ρ_ (F.obj A ⊗ F.obj A)).hom).mp
  erw [← rightUnitor_naturality_assoc, t]
  erw [Category.assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ, id_whiskerRight,
    Category.id_comp]
  simp only [Category.assoc, whiskerLeft_comp, MonoidalCategory.tensorHom_def']
  monoidal

variable [BraidedCategory C] (J : C ⥤ Center B) [J.Braided]
  {I : B ⥤ C} (j : J ⋙ Center.forget B ⊣ I)

/-- The braiding of a central tensor functor makes the algebra `R(𝟙)` commutative. -/
theorem inducedUnit_commutative : IsCommMonObj (inducedUnitAlgebra j).X where
  mul_comm := by
    let A := (inducedUnitAlgebra j).X
    let e := j.counit.app (𝟙_ B)
    let P := J ⋙ Center.forget B
    apply (j.homEquiv _ _).symm.injective
    change P.map ((β_ A A).hom ≫ μ[A]) ≫ e = P.map μ[A] ≫ e
    apply (cancel_epi (Functor.LaxMonoidal.μ P A A)).mp
    have br : Functor.LaxMonoidal.μ P A A ≫ P.map (β_ A A).hom =
        ((J.obj A).2.β (J.obj A).1).hom ≫ Functor.LaxMonoidal.μ P A A := by
      change (𝟙 _ ≫ (Functor.LaxMonoidal.μ J A A).f) ≫ (J.map (β_ A A).hom).f =
        _ ≫ 𝟙 _ ≫ (Functor.LaxMonoidal.μ J A A).f
      rw [Category.id_comp]
      exact congrArg Center.Hom.f (Functor.LaxBraided.braided (F := J) A A)
    rw [P.map_comp, Category.assoc, ← Category.assoc, br, Category.assoc]
    erw [inducedUnit_mul_counit j]
    exact (FullCenter.product_crossing (FusionCenter.centralMap_unit (J.obj A) e) e).symm

end Algebra

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} {B : Type w}
  [Category.{v} C] [Category.{v} B] [FusionCategory k C] [FusionCategory k B]
  {F : C ⥤ B} [F.Monoidal] [F.Additive] {R : B ⥤ C} (a : F ⊣ R)

/-- If `R(𝟙) ≅ 𝟙`, then `X ≅ R(F(X))` by the projection formula. Consequently
the counit at `F(X)` is a split epimorphism between isomorphic objects. -/
def fullyFaithfulOfUnitIso (h : 𝟙_ C ≅ R.obj (𝟙_ B)) : F.FullyFaithful := by
  letI := leftAction F
  letI := faithful_of_fusionTensorFunctor k F
  letI (X : C) : IsIso (a.unit.app X) := by
    let e : X ≅ R.obj (F.obj X) := (ρ_ X).symm ≪≫ whiskerLeftIso X h ≪≫
      ModuleInternalHom.lineator (unitInternalHom a) X (𝟙_ B) ≪≫ R.mapIso (ρ_ (F.obj X))
    let : Epi (a.counit.app (F.obj X)) := epi_of_epi_fac (a.left_triangle_components X)
    let : IsIso (a.counit.app (F.obj X)) := isIso_of_epi_of_fusionFPDim k _
      (fusionFPDim_iso k (F.mapIso e.symm))
    let : IsIso (F.map (a.unit.app X)) := isIso_of_comp_hom_eq_id _ (a.left_triangle_components X)
    exact isIso_of_reflects_iso _ F
  letI : IsIso a.unit := NatIso.isIso_of_isIso_app _
  exact a.fullyFaithfulLOfIsIsoUnit

variable [CharZero k] [BraidedCategory C] (J : C ⥤ Center B) [J.Braided] [J.Additive] [J.Linear k]
  {I : B ⥤ C} (j : J ⋙ Center.forget B ⊣ I)

/-- The right adjoint of a linear central tensor functor applied to the tensor
unit is a connected étale algebra, with its internal End multiplication. -/
theorem inducedUnit_connectedEtale : IsConnectedEtaleAlgebraObject k (inducedUnitAlgebra j).X := by
  let := leftAction (J ⋙ Center.forget B)
  refine ⟨⟨inducedUnit_commutative J j,
    ModuleInternalHom.separable_endAlgebra k (unitInternalHom j)
      (IsMultifusionCategory.semisimple (k := k))⟩, ?_⟩
  let l := (LinearAdjunction.homEquiv k j (𝟙_ C) (𝟙_ B)).trans
    (Linear.homCongr k (Functor.Monoidal.εIso (J ⋙ Center.forget B)).symm (Iso.refl _))
  change Module.finrank k (𝟙_ C ⟶ I.obj (𝟙_ B)) = 1
  rw [l.finrank_eq]
  let s := AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ B))) (IsTensorCategory.unit_scalars (k := k))
  rw [← (End.linearEquiv (X := 𝟙_ B) (R := k)).finrank_eq, ← s.toLinearEquiv.finrank_eq,
    Module.finrank_self]

/-- Any linear central tensor functor out of a completely anisotropic braided
fusion category is fully faithful after forgetting the central structure. -/
def fullyFaithfulOfAnisotropic (h : IsCompletelyAnisotropic k C) :
    (J ⋙ Center.forget B).FullyFaithful := by
  classical
  letI := Abelian.hasFiniteBiproducts (C := C)
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  letI := Fintype.ofFinite (SimpleClass C)
  let j := (SemisimpleAdjoint.exists_rightAdjoint k (J ⋙ Center.forget B)).choose_spec.some
  let e := (h _ (inducedUnit_connectedEtale k J j)).some
  exact fullyFaithfulOfUnitIso k j ((Mon.forget C).mapIso e)

end CatLib.TensorFunctor
