/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:48:01 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralBaseChange
public import CatLib.TensorCategory.Equivariantization.MonoidalFunctor
public import CatLib.TensorCategory.Module.FiniteModules

/-! # Equivariance of base change for central algebras

If `e : B ≅ F(A)` intertwines the actions of `G`, changing scalars
commutes with twisting. The comparison is the identity on underlying
objects, even though its source and target have different module structures.
It respects the monoidal structures defined by the relative tensor products.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralMonObj.BaseChange
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction GaloisAlgebra
open Functor.LaxLeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction CentralMonObj
set_option backward.isDefEq.respectTransparency false

variable {C D G : Type*} [Group G] [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {A : Mon C} {B : Mon D} [CentralMonObj A.X] [CentralMonObj B.X]
    (e : BaseChange F A B) (ρ : G →* End A) (σ : G →* End B)

/-- The scalar identification carries each automorphism `σ(g)` to `F(ρ(g))`. -/
def Intertwines : Prop := ∀ g, actHom B σ g ≫ e.algebra.hom.hom =
    e.algebra.hom.hom ≫ F.map (actHom A ρ g)

/-- The two twisted module structures coincide on the carrier `F(M)`. -/
def twistIso (h : e.Intertwines ρ σ) (g : G) (M : RightModules A.X) :
    (twist B σ g).obj (e.functor.obj M) ≅ e.functor.obj ((twist A ρ g).obj M) :=
  Monad.Algebra.isoMk (Iso.refl (F.obj M.A)) (by
    change 𝟙 _ ▷ B.X ≫ F.obj M.A ◁ e.algebra.hom.hom ≫ μ F M.A A.X ≫
        F.map (M.A ◁ actHom A ρ g⁻¹ ≫ M.a) =
      (F.obj M.A ◁ actHom B σ g⁻¹ ≫ F.obj M.A ◁ e.algebra.hom.hom ≫
        μ F M.A A.X ≫ F.map M.a) ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.comp_id, ← whiskerLeft_comp_assoc, h,
      whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, F.map_comp])

/-- Scalar change is a module functor for the two `Discrete G` actions. -/
@[instance_reducible] def leftLinear (h : e.Intertwines ρ σ) :
    letI := action A ρ
    letI := action B σ
    e.functor.LeftLinear (Discrete G) := by
  letI := action A ρ
  letI := action B σ
  letI : e.functor.LaxLeftLinear (Discrete G) := {
    μₗ g M := (e.twistIso ρ σ h g.as M).hom
    μₗ_naturality_left := by
      rintro ⟨g⟩ ⟨j⟩ f M
      obtain rfl : g = j := Discrete.eq_of_hom f
      erw [Subsingleton.elim f (𝟙 _), MonoidalLeftAction.id_actionHomLeft,
        MonoidalLeftAction.id_actionHomLeft, e.functor.map_id, Category.comp_id, Category.id_comp]
    μₗ_naturality_right := by
      intro g M N f
      apply Monad.Algebra.Hom.ext
      exact (Category.comp_id (F.map f.f)).trans (Category.id_comp (F.map f.f)).symm
    μₗ_associativity := by
      intro g j M
      apply Monad.Algebra.Hom.ext
      change 𝟙 _ ≫ F.map (𝟙 M.A) = 𝟙 (F.obj M.A) ≫ 𝟙 _ ≫ 𝟙 _
      rw [F.map_id, Category.id_comp, Category.id_comp]
    μₗ_unitality := by
      intro M
      apply Monad.Algebra.Hom.ext
      change 𝟙 (F.obj M.A) = 𝟙 _ ≫ F.map (𝟙 M.A)
      rw [F.map_id, Category.id_comp] }
  letI (g : Discrete G) (M : RightModules A.X) : IsIso (μₗ e.functor g M) :=
    (e.twistIso ρ σ h g.as M).isIso_hom
  exact ModuleInternalHom.leftLinearOfIsIso (C := Discrete G) e.functor

/-- An equivariant base change is an equivalence whenever `F` is. -/
def equivariantEquivalence [F.IsEquivalence] (h : e.Intertwines ρ σ) :
    letI := action A ρ
    letI := action B σ
    ModuleEquivalence (Discrete G) (RightModules A.X) (RightModules B.X) := by
  letI := action A ρ
  letI := action B σ
  exact { toFunctor := e.functor, linear := e.leftLinear ρ σ h }

section Linear
variable [Preadditive C] [Preadditive D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [F.Additive]

instance additive : e.functor.Additive where
  map_add {_ _ f g} := Monad.Algebra.Hom.ext (F.map_add (f := f.f) (g := g.f))

instance linear (k : Type*) [Field k] [Linear k C] [Linear k D]
    [MonoidalLinear k C] [MonoidalLinear k D] [F.Linear k] : e.functor.Linear k where
  map_smul f a := Monad.Algebra.Hom.ext (F.map_smul a f.f)

end Linear

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [PreservesColimitsOfShape WalkingParallelPair F]
    [IsCentralAction A ρ] [IsCentralAction B σ]

/-- The comparison `S_g F ≅ F T_g` preserves the tensor unit and the tensorator.
On the unit this is the intertwining equation for `g⁻¹`. -/
theorem lineator_monoidal (h : e.Intertwines ρ σ) (g : G) :
    letI := action A ρ
    letI := action B σ
    letI := monoidalAction A ρ
    letI := monoidalAction B σ
    letI := e.leftLinear ρ σ h
    (lineatorIso e.functor g).hom.IsMonoidal := by
  let := action A ρ
  let := action B σ
  let := monoidalAction A ρ
  let := monoidalAction B σ
  let := e.leftLinear ρ σ h
  constructor
  · apply Monad.Algebra.Hom.ext
    change (actHom B σ g⁻¹ ≫ e.algebra.hom.hom) ≫ 𝟙 _ =
      e.algebra.hom.hom ≫ F.map (actHom A ρ g⁻¹)
    rw [Category.comp_id, h]
  · intro M N
    apply Monad.Algebra.Hom.ext
    let P := e.functor.obj M
    let Q := e.functor.obj N
    let S := twist B σ g
    let T := twist A ρ g
    apply (cancel_epi (tensorQuotient (S.obj P) (S.obj Q))).mp
    change _ ≫ ((twistTensorIso B σ g P Q).hom.f ≫ (μ e.functor M N).f) ≫ 𝟙 _ =
      _ ≫ ((e.twistIso ρ σ h g M).hom ⊗ₘ (e.twistIso ρ σ h g N).hom).f ≫
        (μ e.functor (T.obj M) (T.obj N)).f ≫ F.map (twistTensorIso A ρ g M N).hom.f
    rw [Category.comp_id, quotient_twistTensorIso_assoc]
    erw [quotient_μ, tensorQuotient_natural_assoc, quotient_μ_assoc,
      ← F.map_comp, quotient_twistTensorIso]
    change _ = (𝟙 (F.obj M.A) ⊗ₘ 𝟙 (F.obj N.A)) ≫ _
    rw [id_tensorHom_id, Category.id_comp]
    rfl

end CatLib.CentralMonObj.BaseChange
