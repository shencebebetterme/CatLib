/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:54:07 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.AugmentedModules
public import CatLib.TensorCategory.Distinguished.Cayley
public import CatLib.TensorCategory.Module.FiniteModules

/-! # The object of right integrals for an augmented algebra

Currying the two right actions gives an equalizer in the base category.
Its universal property also computes the invariants of free modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory MonoidalCategory Category Limits RightModules
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {A : Mon C} (e : A ⟶ Mon.trivial C)

def Invariant {X : C} (t : X ⟶ A.X) : Prop :=
  t ▷ A.X ≫ μ[A.X] = X ◁ e.hom ≫ (ρ_ X).hom ≫ t

structure Integral (I : C) where
  ι : I ⟶ A.X
  mono : Mono ι
  invariant : Invariant e ι
  lift {X : C} (t : X ⟶ A.X) : Invariant e t → ∃ f : X ⟶ I, f ≫ ι = t

attribute [instance] Integral.mono

theorem invariant_iff {X : C} (t : X ⟶ A.X) :
    Invariant e t ↔
      t ≫ tensorRightHomEquiv A.X A.X (A.Xᘁ) A.X μ[A.X] =
      t ≫ tensorRightHomEquiv A.X A.X (A.Xᘁ) A.X (A.X ◁ e.hom ≫ (ρ_ A.X).hom) := by
  rw [← (tensorRightHomEquiv X A.X (A.Xᘁ) A.X).symm.injective.eq_iff,
    tensorRightHomEquiv_symm_naturality,tensorRightHomEquiv_symm_naturality,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply,← whisker_exchange_assoc]
  erw [rightUnitor_naturality]
  rfl

theorem exists_integral [HasEqualizers C] : ∃ I, Nonempty (Integral e I) := by
  let f := tensorRightHomEquiv A.X A.X (A.Xᘁ) A.X μ[A.X]
  let g := tensorRightHomEquiv A.X A.X (A.Xᘁ) A.X (A.X ◁ e.hom ≫ (ρ_ A.X).hom)
  exact ⟨equalizer f g,⟨⟨equalizer.ι f g,inferInstance,
    (invariant_iff e _).mpr (equalizer.condition _ _),fun t h =>
      ⟨equalizer.lift t ((invariant_iff e t).mp h),equalizer.lift_ι _ _⟩⟩⟩⟩

abbrev trivial : RightModules A.X := (restrictCharacter A e).obj (𝟙_ C)
abbrev free (A : Mon C) := (rightModuleMonad A.X).free

theorem lift_invariant (P : C) (g : (Pᘁ : C) ⟶ A.X) :
    let f := η_ P (Pᘁ) ≫ P ◁ g
    f ▷ A.X ≫ ((free A).obj P).a = (trivial e).a ≫ f ↔ Invariant e g := by
  dsimp only
  rw [restrictCharacter_action,free_action]
  let w : ((Pᘁ : C) ⊗ A.X ⟶ A.X) ≃ (𝟙_ C ⊗ A.X ⟶ P ⊗ A.X) :=
    (Iso.homCongr ((α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ (Pᘁ : C)) A.X).symm
      (Iso.refl _)).trans (tensorLeftHomEquiv _ P (Pᘁ) A.X)
  unfold Invariant
  rw [← w.injective.eq_iff]
  dsimp [w,Iso.homCongr,tensorLeftHomEquiv,whiskerRightIso]
  apply iff_of_eq
  congr 1
  · monoidal
  · calc
      _ = (𝟙_ C) ◁ e.hom ≫ η_ P (Pᘁ) ▷ (𝟙_ C) ≫ (ρ_ _).hom ≫ P ◁ g := by monoidal
      _ = _ := by
        erw [whisker_exchange_assoc]
        monoidal

variable {e} {I : C} (d : Integral e I)

theorem Integral.inject (P : C) (x : 𝟙_ C ⟶ P ⊗ I) :
    (x ≫ P ◁ d.ι) ▷ A.X ≫ ((free A).obj P).a =
      (trivial e).a ≫ x ≫ P ◁ d.ι := by
  obtain ⟨u, rfl⟩ := (tensorLeftHomEquiv (𝟙_ C) P (Pᘁ) I).surjective x
  let g := (ρ_ (Pᘁ : C)).inv ≫ u
  have eq : tensorLeftHomEquiv (𝟙_ C) P (Pᘁ) I u = η_ P (Pᘁ) ≫ P ◁ g := by
    dsimp [tensorLeftHomEquiv,g]
    monoidal
  rw [eq,assoc,← whiskerLeft_comp]
  apply (lift_invariant e P _).mpr
  rw [Invariant,comp_whiskerRight,assoc,d.invariant,← whisker_exchange_assoc]
  erw [rightUnitor_naturality_assoc,assoc]

def Integral.into (P : C) (x : 𝟙_ C ⟶ P ⊗ I) : trivial e ⟶ (free A).obj P :=
  ⟨x ≫ P ◁ d.ι, d.inject P x⟩

theorem Integral.surj (P : C) : Function.Surjective (d.into P) := by
  intro f
  obtain ⟨u,h⟩ := (tensorLeftHomEquiv (𝟙_ C) P (Pᘁ) A.X).surjective f.f
  let g := (ρ_ (Pᘁ : C)).inv ≫ u
  have eq : f.f = η_ P (Pᘁ) ≫ P ◁ g := by
    rw [← h]
    dsimp [tensorLeftHomEquiv,g]
    monoidal
  have hg : Invariant e g := (lift_invariant e P g).mp (by
    rw [← eq]
    exact hom_comm _ f)
  obtain ⟨v,hv⟩ := d.lift g hg
  refine ⟨η_ P (Pᘁ) ≫ P ◁ v,?_⟩
  apply Monad.Algebra.Hom.ext
  change (η_ P (Pᘁ) ≫ P ◁ v) ≫ P ◁ d.ι = f.f
  rw [assoc,← whiskerLeft_comp,hv,eq]

section Linear
variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C]

def Integral.invariants (P : C) :
    (𝟙_ C ⟶ P ⊗ I) ≃ₗ[k] (trivial e ⟶ (free A).obj P) :=
  let := (tensorLeftAdjunction P (Pᘁ : C)).isRightAdjoint
  let : Mono (P ◁ d.ι) := (tensorLeft P).map_mono d.ι
  LinearEquiv.ofBijective ({
    toFun := d.into P
    map_add' x y := Monad.Algebra.Hom.ext (Preadditive.add_comp _ _ _ x y (P ◁ d.ι))
    map_smul' r x := Monad.Algebra.Hom.ext (Linear.smul_comp _ _ _ r x (P ◁ d.ι)) } : (𝟙_ C ⟶ P ⊗ I) →ₗ[k] (trivial e ⟶ (free A).obj P))
    ⟨fun _ _ h => (cancel_mono (P ◁ d.ι)).mp (congrArg (fun f => f.f) h), d.surj P⟩

end Linear
end CatLib.Augmented
