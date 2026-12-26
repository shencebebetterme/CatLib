/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:16:52 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.LocalModules
public import CatLib.TensorCategory.Condensation.TensorQuotient
public import CatLib.CategoryTheory.Monoidal.BraidingDescent

/-! # Descending the braiding to local modules

For local modules the braiding is characterized by `c̄ ∘ q = q ∘ c`
on the balanced quotient.
See Davydov–Müger–Nikshych–Ostrik, §3.5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits RightModules
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A]

namespace RightModules
variable (M N : RightModules A) {T : C} (f : N.A ⊗ M.A ⟶ T)
  (bal : N.a ▷ M.A ≫ f = (α_ N.A A M.A).hom ≫ N.A ◁ M.action.braidedLeftAction ≫ f)

include bal in
/-- For local `M`, moving the `A`-action across `c_{M,N}` under a balanced map
gives the right-linearity equation for the descended crossing. -/
theorem crossing_action (loc : IsLocalModule A M) :
    (β_ M.A N.A).hom ▷ A ≫ (α_ N.A M.A A).hom ≫ N.A ◁ M.a ≫ f =
      (α_ M.A N.A A).hom ≫ M.A ◁ N.a ≫ (β_ M.A N.A).hom ≫ f := by
  change ((β_ M.A A).hom ≫ (β_ A M.A).hom) ≫ M.a = M.a at loc
  rw [braiding_naturality_right_assoc, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, bal, Iso.inv_hom_id_assoc,
    RightModuleObject.braidedLeftAction, action, whiskerLeft_comp]
  simpa only [whiskerLeft_comp, Category.assoc] using
    congrArg (fun g => (β_ M.A N.A).hom ▷ A ≫ (α_ N.A M.A A).hom ≫ N.A ◁ g ≫ f) loc.symm

include bal in
/-- Precomposing a balanced map with the braiding remains balanced when `M` is local. -/
theorem crossing_balanced (loc : IsLocalModule A M) :
    M.a ▷ N.A ≫ (β_ M.A N.A).hom ≫ f =
      (α_ M.A A N.A).hom ≫ M.A ◁ N.action.braidedLeftAction ≫ (β_ M.A N.A).hom ≫ f := by
  rw [braiding_naturality_left_assoc]
  change (β_ (M.A ⊗ A) N.A).hom ≫ _ = _
  rw [braiding_tensor_left_hom]
  simp only [Category.assoc, RightModuleObject.braidedLeftAction, action, whiskerLeft_comp]
  have h := congrArg ((α_ M.A N.A A).inv ≫ ·) (crossing_action M N f bal loc)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun g => (α_ M.A A N.A).hom ≫ M.A ◁ (β_ A N.A).hom ≫ g) h

variable [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- A local module crosses any right module by the unique map satisfying
`c̄ ∘ q_{M,N} = q_{N,M} ∘ c_{M,N}`. -/
def localCrossing (loc : IsLocalModule A M) : M ⊗ N ⟶ N ⊗ M where
  f := tensorDesc M N _ (crossing_balanced M N _ (tensorQuotient_balanced N M) loc)
  h := by
    let g := tensorDesc M N _ (crossing_balanced M N _ (tensorQuotient_balanced N M) loc)
    change g ▷ A ≫ _ = _ ≫ g
    have eq : tensorQuotient M N ≫ g = (β_ M.A N.A).hom ≫ tensorQuotient N M :=
      tensorQuotient_desc ..
    apply (cancel_epi (tensorQuotient M N ▷ A)).mp
    rw [← comp_whiskerRight_assoc, eq, comp_whiskerRight, Category.assoc, tensorQuotient_action,
      tensorQuotient_action_assoc, eq]
    exact crossing_action M N _ (tensorQuotient_balanced N M) loc

@[reassoc (attr := simp)] theorem tensorQuotient_localCrossing (loc : IsLocalModule A M) :
    tensorQuotient M N ≫ (localCrossing M N loc).f = (β_ M.A N.A).hom ≫ tensorQuotient N M :=
  tensorQuotient_desc M N _ (crossing_balanced M N _ (tensorQuotient_balanced N M) loc)

/-- The inverse ambient braiding is balanced for the two local module actions. -/
theorem inverse_balanced (m : IsLocalModule A M) (n : IsLocalModule A N) :
    N.a ▷ M.A ≫ (β_ M.A N.A).inv ≫ tensorQuotient M N =
      (α_ N.A A M.A).hom ≫ N.A ◁ M.action.braidedLeftAction ≫
        (β_ M.A N.A).inv ≫ tensorQuotient M N := by
  have lm := (isLocalModule_iff M).mp m
  have ln := (isLocalModule_iff N).mp n
  let q := tensorQuotient M N
  have bal : M.a ▷ N.A ≫ q = (α_ M.A A N.A).hom ≫ M.A ◁ ((β_ N.A A).inv ≫ N.a) ≫ q := by
    rw [← ln]
    exact tensorQuotient_balanced M N
  change _ = (α_ N.A A M.A).hom ≫ N.A ◁ ((β_ A M.A).hom ≫ M.a) ≫ (β_ M.A N.A).inv ≫ q
  rw [lm]
  let : BraidedCategory C := reverseBraiding C
  exact crossing_balanced N M q bal ((isLocalModule_iff N).2 ln.symm)

/-- The inverse of `c̄_{M,N}` descends from `c_{M,N}⁻¹` when both modules are local. -/
def localCrossingIso (m : IsLocalModule A M) (n : IsLocalModule A N) : M ⊗ N ≅ N ⊗ M := by
  let g := tensorDesc N M _ (inverse_balanced M N m n)
  have p : tensorQuotient N M ≫ g = (β_ M.A N.A).inv ≫ tensorQuotient M N :=
    tensorQuotient_desc ..
  have iso : IsIso (localCrossing M N m).f := ⟨g, by
    apply (cancel_epi (tensorQuotient M N)).mp
    rw [tensorQuotient_localCrossing_assoc, p, Iso.hom_inv_id_assoc, Category.comp_id], by
    apply (cancel_epi (tensorQuotient N M)).mp
    rw [← Category.assoc, p, Category.assoc, tensorQuotient_localCrossing,
      Iso.inv_hom_id_assoc, Category.comp_id]⟩
  let : IsIso ((rightModuleMonad A).forget.map (localCrossing M N m)) := iso
  let := isIso_of_reflects_iso (localCrossing M N m) (rightModuleMonad A).forget
  exact asIso (localCrossing M N m)

end RightModules

namespace LocalModules

variable (A : C) [MonObj A]

/-- Forget both locality and the action, sending `(M,ρ) ↦ M`. -/
abbrev forget : LocalModules A ⥤ C := (IsLocalModule A).ι ⋙ (rightModuleMonad A).forget

variable [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The unit of the forgetful functor is the unit of the algebra. -/
@[simp] theorem forget_ε :
    Functor.LaxMonoidal.ε (forget A) = MonObj.one (X := A) := by
  change (MonObj.one (X := A) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _ = _
  simp

@[simp] theorem forget_tensorator (M N : LocalModules A) :
    Functor.LaxMonoidal.μ (forget A) M N = tensorQuotient M.obj N.obj := by
  change Functor.LaxMonoidal.μ (rightModuleMonad A).forget M.obj N.obj ≫ 𝟙 _ = _
  rw [Category.comp_id, RightModules.forget_tensorator]

/-- The local braiding is induced by the ambient crossing, `c̄ ∘ q_{M,N} = q_{N,M} ∘ c`.
Naturality and both hexagons descend along the epimorphic tensor quotients. -/
instance braided : BraidedCategory (LocalModules A) := by
  let F := forget A
  let (M N : LocalModules A) : Epi (Functor.LaxMonoidal.μ F M N) := by
    rw [forget_tensorator]; infer_instance
  let (M N P : LocalModules A) : Epi (Functor.LaxMonoidal.μ F M N ▷ F.obj P) := by
    rw [forget_tensorator]; infer_instance
  let (M N P : LocalModules A) : Epi (F.obj M ◁ Functor.LaxMonoidal.μ F N P) := by
    rw [forget_tensorator]; infer_instance
  apply braidingOfEpiTensorators F (fun M N =>
    (IsLocalModule A).isoMk (localCrossingIso M.obj N.obj M.property N.property))
  intro M N
  rw [forget_tensorator, forget_tensorator]
  exact tensorQuotient_localCrossing M.obj N.obj M.property

@[reassoc] theorem quotient_braiding (M N : LocalModules A) :
    tensorQuotient M.obj N.obj ≫ (forget A).map (β_ M N).hom =
      (β_ M.obj.A N.obj.A).hom ≫ tensorQuotient N.obj M.obj :=
  tensorQuotient_localCrossing M.obj N.obj M.property

/-- When `θ_A = id`, the ambient twist descends as a balanced twist on `C_A⁰`;
the identity `θ_{M⊗_A N} = (θ_M ⊗_A θ_N) ∘ c̄_{N,M} ∘ c̄_{M,N}` holds on the quotient. -/
def twist (t : BraidingTwist C) (ht : t.θ.hom.app A = 𝟙 A) : BraidingTwist (LocalModules A) where
  θ := localModuleTwist t ht
  tensor M N := by
    apply (forget A).map_injective
    apply (cancel_epi (tensorQuotient M.obj N.obj)).mp
    change tensorQuotient M.obj N.obj ≫ t.θ.hom.app (M.obj ⊗ N.obj).A = _
    have nat : tensorQuotient M.obj N.obj ≫ t.θ.hom.app (M.obj ⊗ N.obj).A =
        t.θ.hom.app (M.obj.A ⊗ N.obj.A) ≫ tensorQuotient M.obj N.obj :=
      t.θ.hom.naturality _
    rw [nat]
    rw [t.tensor]
    simp only [doubleBraiding, Iso.trans_hom, Functor.map_comp, Category.assoc]
    erw [quotient_braiding_assoc A M N, quotient_braiding_assoc A N M]
    have h := Functor.LaxMonoidal.μ_natural (forget A)
      ((localModuleTwist t ht).hom.app M) ((localModuleTwist t ht).hom.app N)
    simp only [forget_tensorator] at h
    exact congrArg (fun g => (β_ M.obj.A N.obj.A).hom ≫ (β_ N.obj.A M.obj.A).hom ≫ g) h

end LocalModules
end CatLib
