/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:44:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import CatLib.FusionCategory.Center.Colimits
public import CatLib.TensorCategory.Braided.Twist
public import CatLib.TensorCategory.Condensation.CentralTensor
public import CatLib.TensorCategory.Condensation.InductionCentralizer
public import CatLib.TensorCategory.Condensation.ReverseTensor
public import CatLib.TensorCategory.Exactness.TensorImages
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # Free modules form a central functor (EGNO 8.8.10)

Use the relative tensor product defined by the negative crossing, as in EGNO
(8.24)–(8.25). Reversing the braiding in the positive construction recovers
the original braiding on the source. No rigidity of the module category is
required. Rigidity of the base gives preservation of the coequalizers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits RightModules Functor.LaxMonoidal
open Functor.OplaxMonoidal (δ)
set_option backward.isDefEq.respectTransparency false

namespace CentralCondensation

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

local notation "T" => rightModuleMonad A

/-- Multiplying two free modules sends the pair of free generators to the
free generator on their tensor product. -/
private theorem freeGenerator_tensorator (X Y : C) :
    ((T).η.app X ⊗ₘ (T).η.app Y) ≫ tensorQuotient ((T).free.obj X) ((T).free.obj Y) ≫
        (μ (T).free X Y).f = (T).η.app (X ⊗ Y) := by
  erw [← unit_freeCotensorator_assoc A X Y, ← Monad.Algebra.comp_f,
    Functor.Monoidal.δ_μ, Monad.Algebra.id_f, Category.comp_id]

variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [PreservesColimitsOfShape WalkingParallelPair (Center.forget C)]

local notation "J" => induction A ⋙ Center.forget (RightModules A)

/-- The tensorator on central induction has the same value on generators
as the free tensorator. Forgetting from the center carries its balanced
quotient to the quotient comparison used in central descent. -/
private theorem inductionGenerator_tensorator (X Y : C) :
    ((T).η.app X ⊗ₘ (T).η.app Y) ≫ tensorQuotient ((J).obj X) ((J).obj Y) ≫
        (μ (J) X Y).f = (T).η.app (X ⊗ Y) := by
  let G := @Center.ofBraided C _ _ (reverseBraiding C)
  let B := (centralAlgebra A).X
  let R := rightModuleMonad B
  let L := freeLocalLift A
  have un (Z : Center C) : (R.η.app Z).f = (T).η.app Z.1 := by
    change (((ρ_ Z).inv ≫ Z ◁ MonObj.one (X := B)) : Z ⟶ _).f = _
    simp only [Center.comp_f, Center.rightUnitor_inv_f, Center.whiskerLeft_f]
    change (ρ_ Z.1).inv ≫ Z.1 ◁ (𝟙 _ ≫ MonObj.one (X := A)) =
      (ρ_ Z.1).inv ≫ Z.1 ◁ MonObj.one (X := A)
    rw [Category.id_comp]
  have gen := congrArg Center.Hom.f (freeGenerator_tensorator B (G.obj X) (G.obj Y))
  erw [Center.comp_f, Center.comp_f, Center.tensorHom_f, un, un, un] at gen
  change _ ≫ tensorQuotient (underlying A (L.obj X).obj) (underlying A (L.obj Y).obj) ≫
    (𝟙 _ ≫ (underlyingTensorIso A (L.obj X).obj (L.obj Y).obj).hom.f ≫
      (μ R.free (G.obj X) (G.obj Y)).f.f ≫ (𝟙 (X ⊗ Y) ▷ A)) = _
  erw [Category.id_comp, id_whiskerRight, Category.comp_id, quotient_underlyingTensorIso_assoc]
  exact gen

/-- The canonical identification of central induction with the free-module
functor is monoidal for the usual free-forgetful tensorator. -/
instance inductionForgetIso_monoidal : (inductionForgetIso A).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  let e := inductionForgetIso A
  apply (cancel_epi (e.inv.app X ⊗ₘ e.inv.app Y)).mp
  rw [← Category.assoc _ (_ ⊗ₘ _), tensorHom_comp_tensorHom,
    Iso.inv_hom_id_app, Iso.inv_hom_id_app, tensorHom_id, id_whiskerRight, Category.id_comp]
  apply (cancel_epi (δ (T).free X Y)).mp
  rw [Functor.Monoidal.δ_μ]
  apply ((T).adj.homEquiv _ _).injective
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk,
    Monad.Algebra.comp_f, Monad.Algebra.id_f]
  rw [unit_freeCotensorator_assoc]
  have nat := (μ_natural (T).forget (e.inv.app X) (e.inv.app Y)).symm
  simp only [forget_tensorator] at nat
  erw [reassoc_of% nat]
  change _ ≫ (𝟙 (X ⊗ A) ⊗ₘ 𝟙 (Y ⊗ A)) ≫ _ ≫ _ ≫ 𝟙 _ = _
  rw [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  exact (inductionGenerator_tensorator A X Y).trans (Category.comp_id _).symm

end CentralCondensation

namespace RightModules
open CentralCondensation
attribute [local instance] FusionCenter.centerRigid

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [HasCoequalizers C] (A : C) [MonObj A] [IsCommMonObj A]

/-- The canonical free tensorator for the relative tensor product defined by
the left action `ρ_M ∘ c_{M,A}⁻¹` (EGNO (8.24)). -/
@[instance_reducible] def negativeFreeMonoidal :
    letI := negativeMonoidal A
    (rightModuleMonad A).free.Monoidal := by
  let comm := commutative_reverse A
  letI := reverseBraiding C
  letI := comm
  exact freeMonoidal A

/-- EGNO 8.8.10. For any commutative algebra in a rigid braided category with
coequalizers, the free right module functor with EGNO's negative tensor product
has a canonical braided lift to the center. -/
def freeCentralStructure :
    letI := negativeMonoidal A
    letI := negativeFreeMonoidal A
    CentralStructure (rightModuleMonad A).free := by
  let original : BraidedCategory C := inferInstance
  let comm := commutative_reverse A
  letI := reverseBraiding C
  letI := comm
  exact @CentralStructure.mk C _ _ original (RightModules A) _ _ _ _
    (induction A) (inductionBraided A) (inductionForgetIso A) (inductionForgetIso_monoidal A)

/-- The balanced quotient for the negative tensor product. -/
abbrev negativeTensorQuotient (M N : RightModules A) :
    letI := negativeMonoidal A
    M.A ⊗ N.A ⟶ (M ⊗ N).A := by
  let comm := commutative_reverse A
  letI := reverseBraiding C
  letI := comm
  exact tensorQuotient M N

/-- The central crossing on the free generator is the original braiding
`c_{X,N}` of the base category, as in EGNO (8.27). -/
theorem freeCentralStructure_crossing (X : C) (N : RightModules A) :
    letI := negativeMonoidal A
    let Z := (freeCentralStructure A).lift.obj X
    ((rightModuleMonad A).η.app X ▷ N.A ≫ negativeTensorQuotient A Z.1 N) ≫
        (Z.2.β N).hom.f =
      (β_ X N.A).hom ≫ N.A ◁ (rightModuleMonad A).η.app X ≫ negativeTensorQuotient A N Z.1 := by
  let comm := commutative_reverse A
  let := reverseBraiding C
  let := comm
  have h := inductionTensorIso_crossing A X N
  rw [inductionTensorIso_hom] at h
  exact h

end

open MonObj

/-- Over a tensor category, the free functor is also exact, faithful and linear
for every nonzero commutative algebra. The unit of the algebra embeds the tensor
unit, so that the free generators detect equality of maps. -/
theorem negativeFree_isTensorFunctor (k : Type*) [Field k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A]
    (nz : ¬ IsZero A) :
    letI := negativeMonoidal A
    letI := negativeFreeMonoidal A
    IsTensorFunctor k (rightModuleMonad A).free := by
  let T := rightModuleMonad A
  let := negativeMonoidal A
  let := negativeFreeMonoidal A
  have ne : η[A] ≠ 0 := by
    intro h
    apply nz
    apply IsZero.of_epi_eq_zero (λ_ A).hom
    rw [← MonObj.one_mul, h, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  let := RingCategory.simpleUnit (C := C) k
  let := mono_of_nonzero_from_simple ne
  refine { toLinear := inferInstance, map_injective := ?_, exactSeq := ?_ }
  · intro X Y f g h
    have m : Mono (Y ◁ η[A]) := by simpa using MultiringCategory.mono_tensorHom k (𝟙 Y) η[A]
    have unit : Mono (T.η.app Y) := inferInstanceAs (Mono ((ρ_ Y).inv ≫ Y ◁ η[A]))
    apply (cancel_mono (T.η.app Y)).mp
    change (𝟭 C).map f ≫ _ = (𝟭 C).map g ≫ _
    rw [T.η.naturality, T.η.naturality]
    exact congrArg (fun t => T.η.app X ≫ t) (congrArg Monad.Algebra.Hom.f h)
  · intro S hs
    have he : ((S.map T.free).map T.forget).ShortExact := tensorRight_shortExact A hs
    exact ShortComplex.ShortExact.mk' (T.forget.reflects_exact_of_faithful _ he.exact)
      (T.forget.mono_of_mono_map he.mono_f) (T.forget.epi_of_epi_map he.epi_g)

end RightModules
end CatLib
