/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:56:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.AdjointRelativeTensor
public import CatLib.TensorCategory.Module.AdjointTensorator

/-! # Bimodules over right-adjoint algebras

Full faithfulness on right modules lifts to bimodules for a faithful lax
monoidal functor with epimorphic tensorators. The comparison for relative
tensor products then makes the endobimodule functor strong monoidal
when base change is along a right adjoint satisfying the projection
formula and preserving and reflecting coequalizers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorFunctor Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {R : D ⥤ C} [R.LaxMonoidal]

/-- Full faithfulness on right modules also detects the left action, as
long as the relevant comparison maps are epimorphisms. -/
def mapFullyFaithfulOfRight [R.Faithful] (A B : Mon D)
    [∀ X : D, Epi (μ R A.X X)] (ff : (RightModules.laxImage R B).FullyFaithful) :
    (map R A B).FullyFaithful where
  preimage {M N} f := by
    let g : (RightModules.laxImage R B).obj (right M) ⟶ (RightModules.laxImage R B).obj (right N) :=
      ⟨f.hom, f.right_act_hom.symm⟩
    let h := ff.preimage g
    have eq : R.map h.f = f.hom := congrArg Monad.Algebra.Hom.f (ff.map_preimage g)
    refine ⟨h.f, ?_, h.h.symm⟩
    apply R.map_injective
    apply (cancel_epi (μ R A.X M.X)).mp
    erw [R.map_comp, R.map_comp, eq, ← μ_natural_right_assoc, eq, ← Category.assoc]
    exact f.left_act_hom
  map_preimage {M N} f := by
    let g : (RightModules.laxImage R B).obj (right M) ⟶ (RightModules.laxImage R B).obj (right N) :=
      ⟨f.hom, f.right_act_hom.symm⟩
    exact Bimod.hom_ext _ _ (congrArg Monad.Algebra.Hom.f (ff.map_preimage g))
  preimage_map {M N} f := by
    let g : right M ⟶ right N := ⟨f.hom, f.right_act_hom.symm⟩
    exact Bimod.hom_ext _ _ (congrArg Monad.Algebra.Hom.f (ff.preimage_map g))

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {F : C ⥤ D} [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal] [ProjectionFormula a]
  [PreservesColimitsOfShape WalkingParallelPair R]
  [ReflectsColimitsOfShape WalkingParallelPair R]

section Forget
variable (R) (A : Mon D)
local notation "G" => map R A A
local notation "V" => Bimod.forget A (B := A)
local notation "U" => Bimod.forget (R.mapMon.obj A) (B := R.mapMon.obj A)

/-- The comparison square with the two forgetful functors, for any
lax monoidal base change. -/
def mapForgetIso : (V) ⋙ R ≅ (G) ⋙ (U) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp; rfl)

instance mapForgetIso_monoidal : NatTrans.IsMonoidal (mapForgetIso R A).hom where
  unit := by
    rw [comp_ε, comp_ε]
    rfl
  tensor M N := by
    rw [comp_μ, comp_μ]
    change (_ ≫ _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫
      tensorProjection (mapObj R M) (mapObj R N) ≫ imageTensorCarrier R M N
    rw [projection_imageTensorCarrier, Category.comp_id, id_tensorHom_id, Category.id_comp]
    rfl

/-- The comparison square commutes on all associative algebras. -/
def mapForgetMonIso :
    (V).mapMon ⋙ R.mapMon ≅ (G).mapMon ⋙ (U).mapMon :=
  Functor.mapMonCompIso.symm ≪≫ Functor.mapMonNatIso (mapForgetIso R A) ≪≫
    Functor.mapMonCompIso

end Forget

include a

/-- Tensoring two right-adjoint images over the image algebra computes
the image of the relative tensor product, including both outer actions. -/
theorem imageTensorHom_isIso {A B E : Mon D} (P : Bimod A B) (Q : Bimod B E) :
    IsIso (imageTensorHom R P Q) := by
  let U := (rightModuleMonad (R.mapMon.obj E).X).forget
  let := tensorByBimodule.imageHom_isIso a Q (right P)
  let t := imageTensorHom R P Q
  let : IsIso t.hom :=
    inferInstanceAs (IsIso (U.map (tensorByBimodule.imageHom R Q (right P))))
  exact (Bimod.isoOfIso (asIso t.hom) t.left_act_hom t.right_act_hom).isIso_hom

/-- The endobimodule base-change functor of the right adjoint is strong
monoidal for every associative algebra. -/
@[instance_reducible] def mapMonoidalOfAdjoint (A : Mon D) :
    (map R A A).Monoidal := by
  let (P Q : Bimod A A) : IsIso (μ (map R A A) P Q) := imageTensorHom_isIso a P Q
  exact Functor.Monoidal.ofLaxMonoidal _

/-- A right adjoint satisfying the same assumptions is fully faithful
on each category of bimodules over two chosen algebras. -/
def mapFullyFaithfulOfAdjoint (A B : Mon D) :
    (map R A B).FullyFaithful := by
  let (X : D) : Epi (a.counit.app X) := epi_of_isColimit_cofork
    (MonadAlgebras.counitPresentation a X)
  let := a.faithful_R_of_epi_counit_app
  let (X : D) := epi_tensorator_of_preservesCoequalizers a A.X X
  let := RightModules.laxImage_isEquivalence_of_preservesCoequalizers a B
  exact mapFullyFaithfulOfRight A B (.ofFullyFaithful _)

end CatLib.Bimodule
