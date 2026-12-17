/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:12:19 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.OrthogonalProjector
public import CatLib.TensorCategory.Condensation.LocalBraiding
public import CatLib.CategoryTheory.DaggerKaroubi

/-! # Unitary local crossings on the orthogonal relative tensor

The orthogonal summand of `M ⊗ N` cut out by the separability projector represents
the underlying object of `M ⊗_A N`. For local dagger modules the descended
crossing is unitary on these tensor products, with inverse induced by `c⁻¹`.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNormalizedQSystem
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits Idempotents RightModules
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]
  (h : IsNormalizedQSystem A) (ub : ∀ X Y : C, IsUnitaryIso (β_ X Y))
  {M N : RightModules A} (m : h.daggerModule M) (n : h.daggerModule N)

/-- The separability inclusion `M → M ⊗ A` into the free module on the carrier. -/
abbrev freeInclusion (M : RightModules A) :=
  ((rightModuleSeparation _ h.frobenius h.special).freeRetract M).i

omit [UnitaryMonoidalCategory C] [BraidedCategory C] [IsCommMonObj A] in
theorem freeInclusion_action (M : RightModules A) : (freeInclusion h M).f ≫ M.a = 𝟙 _ :=
  congrArg Monad.Algebra.Hom.f ((rightModuleSeparation _ h.frobenius h.special).freeRetract M).retract

/-- The object `(M ⊗ N,p)` in the dagger Karoubi envelope, with
`p = (1 ⊗ λ_N) α (ρ_M† ⊗ 1)`, exists without any colimit hypothesis. -/
def orthogonalTensor : DaggerKaroubi C :=
  ⟨⟨M.A ⊗ N.A, balancedProjector M N (freeInclusion h M),
    balancedProjector_idem M N _ (freeInclusion_action h M)⟩, h.balancedProjector_selfAdjoint ub m n⟩

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The ordinary balanced quotient and its canonical section identify the
orthogonal tensor with the actual relative tensor product in the Karoubi envelope. -/
def orthogonalTensorIso : (h.orthogonalTensor ub m n).obj ≅ (toKaroubi C).obj (M ⊗ N).A := by
  let s := tensorSection M N (freeInclusion h M)
  let q := tensorQuotient M N
  have sq : s ≫ q = 𝟙 _ := section_quotient M N _ (freeInclusion_action h M)
  have qs : q ≫ s = (h.orthogonalTensor ub m n).obj.p := quotient_section M N _
  exact {
    hom := ⟨q, by change _ ≫ q ≫ 𝟙 _ = q; rw [← qs, Category.comp_id, Category.assoc, sq, Category.comp_id]⟩
    inv := ⟨s, by change 𝟙 _ ≫ s ≫ _ = s; rw [← qs, Category.id_comp, ← Category.assoc, sq, Category.id_comp]⟩
    hom_inv_id := Karoubi.Hom.ext qs
    inv_hom_id := Karoubi.Hom.ext sq }

variable {L K : LocalModules A} (l : h.daggerModule L.obj) (t : h.daggerModule K.obj)

/-- The local braiding between orthogonal tensor products is the transport of
the actual local-module braiding along the balanced quotient identifications. -/
def orthogonalBraiding : h.orthogonalTensor ub l t ≅ h.orthogonalTensor ub t l :=
  ObjectProperty.isoMk _ (h.orthogonalTensorIso ub l t ≪≫
    (toKaroubi C).mapIso ((LocalModules.forget A).mapIso (β_ L K)) ≪≫ (h.orthogonalTensorIso ub t l).symm)

/-- If the ambient crossing is unitary, the local crossing on orthogonal relative
tensor products satisfies `c̄† = c̄⁻¹`. -/
theorem orthogonalBraiding_unitary : IsUnitaryIso (h.orthogonalBraiding ub l t) := by
  let P := h.orthogonalTensor ub l t
  let Q := h.orthogonalTensor ub t l
  let b := h.orthogonalBraiding ub l t
  let c := β_ L.obj.A K.obj.A
  have hom : b.hom.hom.f = c.hom ≫ Q.obj.p := by
    change tensorQuotient L.obj K.obj ≫ (LocalModules.forget A).map (β_ L K).hom ≫
      tensorSection K.obj L.obj (h.freeInclusion K.obj) = _
    erw [reassoc_of% (LocalModules.quotient_braiding A L K), quotient_section]
    rfl
  have invb : b.inv.hom.f = c.inv ≫ P.obj.p := by
    have w := LocalModules.quotient_braiding A L K
    have wi : tensorQuotient K.obj L.obj ≫ (LocalModules.forget A).map (β_ L K).inv =
        c.inv ≫ tensorQuotient L.obj K.obj := (CommSq.vert_inv (g := c)
          (h := (LocalModules.forget A).mapIso (β_ L K)) ⟨w⟩).w
    change (tensorQuotient K.obj L.obj ≫ (LocalModules.forget A).map (β_ L K).inv) ≫
      tensorSection L.obj K.obj (h.freeInclusion L.obj) = _
    erw [wi, Category.assoc, quotient_section]
    rfl
  have sandwich := (Karoubi.p_comp b.hom.hom).symm
  rw [hom] at sandwich
  have inverse := Karoubi.p_comp b.inv.hom
  rw [invb] at inverse
  apply ObjectProperty.hom_ext
  apply Karoubi.Hom.ext
  change dagger b.hom.hom.f = b.inv.hom.f
  rw [hom, sandwich, invb, DaggerCategory.dagger_comp, DaggerCategory.dagger_comp,
    show dagger P.obj.p = _ from P.property, show dagger Q.obj.p = _ from Q.property, ub, Category.assoc]
  exact inverse

end CatLib.IsNormalizedQSystem
