/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:56:12 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.CentralInduction
public import CatLib.TensorCategory.Condensation.FreeBraiding
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers


/-! # Tensor structure on central descent

For local `A⁺`-modules in the center, the comparison
`UM ⊗_A UN ≅ U(M ⊗_{A⁺} N)` is the coequalizer comparison for central
forgetting. Its centrality follows from that of the quotient in `Z(C)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralCondensation
open CategoryTheory MonoidalCategory Limits RightModules Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [PreservesColimitsOfShape WalkingParallelPair (Center.forget C)]

/-- The carrier of `M ⊗_{A⁺} N` is canonically the relative tensor of the carriers.
The two parallel arrows are the original module actions on the middle copy of `A`. -/
def underlyingTensorIso (M N : RightModules (centralAlgebra A).X) :
    underlying A M ⊗ underlying A N ≅ underlying A (M ⊗ N) := by
  let U := underlying A M
  let V := underlying A N
  let f := M.a ▷ N.A
  let g := (α_ M.A (centralAlgebra A).X N.A).hom ≫ M.A ◁ N.action.braidedLeftAction
  let e := PreservesCoequalizer.iso (Center.forget C) f g
  have eq : tensorQuotient U V ≫ e.hom = (tensorQuotient M N).f :=
    ι_comp_coequalizerComparison f g (Center.forget C)
  refine Monad.Algebra.isoMk e ?_
  change e.hom ▷ A ≫ (M ⊗ N).a.f = (U ⊗ V).a ≫ e.hom
  apply (cancel_epi (tensorQuotient U V ▷ A)).mp
  rw [← comp_whiskerRight_assoc, eq, tensorQuotient_action_assoc, eq]
  exact congrArg Center.Hom.f (tensorQuotient_action M N)

@[reassoc] theorem quotient_underlyingTensorIso (M N : RightModules (centralAlgebra A).X) :
    tensorQuotient (underlying A M) (underlying A N) ≫ (underlyingTensorIso A M N).hom.f =
      (tensorQuotient M N).f :=
  ι_comp_coequalizerComparison (M.a ▷ N.A)
    ((α_ M.A (centralAlgebra A).X N.A).hom ≫ M.A ◁ N.action.braidedLeftAction) (Center.forget C)

local instance (L N : RightModules A) : Epi (μ (rightModuleMonad A).forget L N) := by
  rw [forget_tensorator]; infer_instance
local instance (L N P : RightModules A) :
    Epi (μ (rightModuleMonad A).forget L N ▷ (rightModuleMonad A).forget.obj P) := by
  rw [forget_tensorator]; infer_instance

/-- The coequalizer comparison intertwines the half-braiding on `M ⊗_{A⁺} N`
with the tensor of the two descended half-braidings. -/
def tensorIso (M N : LocalModules (centralAlgebra A).X) :
    (toCenter A).obj M ⊗ (toCenter A).obj N ≅ (toCenter A).obj (M ⊗ N) := by
  let e := underlyingTensorIso A M.obj N.obj
  refine Center.isoMk (⟨e.hom, fun T => ?_⟩ : (toCenter A).obj M ⊗ (toCenter A).obj N ⟶ (toCenter A).obj (M ⊗ N))
  apply descendedHalfBraiding_tensorMap (rightModuleMonad A).forget (underlying A M.obj)
    (underlying A N.obj) (underlying A (M ⊗ N).obj) T M.obj.A.2 N.obj.A.2 (M ⊗ N).obj.A.2
    (crossing A M T) (crossing A N T) (crossing A (M ⊗ N) T) e.hom
    (tensorator_crossing A M T) (tensorator_crossing A N T) (tensorator_crossing A (M ⊗ N) T)
  have eq : μ (rightModuleMonad A).forget (underlying A M.obj) (underlying A N.obj) ≫
      (rightModuleMonad A).forget.map e.hom = (tensorQuotient M.obj N.obj).f := by
    rw [forget_tensorator]
    exact quotient_underlyingTensorIso A M.obj N.obj
  rw [eq]
  exact (tensorQuotient M.obj N.obj).comm T.A

/-- The tensor unit descends to the central regular module `(A,μ)`. -/
def unitIso : 𝟙_ (Center (RightModules A)) ≅ (toCenter A).obj (𝟙_ _) := by
  let I := 𝟙_ (LocalModules (centralAlgebra A).X)
  let e : 𝟙_ (RightModules A) ≅ underlying A I.obj := Monad.Algebra.isoMk (Iso.refl A) (by
    change 𝟙 A ▷ A ≫ (𝟙 _ ≫ MonObj.mul) = MonObj.mul ≫ 𝟙 A
    simp)
  refine Center.isoMk (⟨e.hom, fun N => ?_⟩ : 𝟙_ (Center (RightModules A)) ⟶ (toCenter A).obj I)
  change e.hom ▷ N ≫ crossing A I N = ((λ_ N).hom ≫ (ρ_ N).inv) ≫ N ◁ e.hom
  apply (rightModuleMonad A).forget.map_injective
  apply (cancel_epi (μ (rightModuleMonad A).forget (𝟙_ (RightModules A)) N)).mp
  rw [Functor.map_comp, ← μ_natural_left_assoc, tensorator_crossing, Functor.map_comp]
  have he := LocalModules.unit_localCrossing A N
  rw [← he]
  have q := LocalModules.localCrossing_tensorator A (𝟙_ (LocalModules A)) N
  erw [reassoc_of% q, ← μ_natural_right]
  change 𝟙 A ▷ N.A ≫ (β_ A N.A).hom ≫ _ = (β_ A N.A).hom ≫ N.A ◁ 𝟙 A ≫ _
  erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp]

local notation "U" => Center.forget (RightModules A) ⋙ Monad.forget (rightModuleMonad A)
local notation "V" => LocalModules.forget (Mon.X (centralAlgebra A)) ⋙ Center.forget C

omit [HasCoequalizers (Center C)] [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [PreservesColimitsOfShape WalkingParallelPair (Center.forget C)] in
/-- Forgetting from `Z(C_A)` to `C` has tensorator `q_{M,N}`. -/
theorem centerForget_tensorator (M N : Center (RightModules A)) :
    μ (U) M N = tensorQuotient M.1 N.1 := by
  change μ (rightModuleMonad A).forget M.1 N.1 ≫ 𝟙 _ = _
  rw [Category.comp_id, forget_tensorator]

local instance (M N : Center (RightModules A)) : Epi (μ (U) M N) := by
  rw [centerForget_tensorator]; infer_instance
local instance (M N P : Center (RightModules A)) : Epi (μ (U) M N ▷ (U).obj P) := by
  rw [centerForget_tensorator]; infer_instance

/-- Central descent preserves the unit and tensor by the canonical quotient
isomorphism `UM ⊗_A UN ≅ U(M ⊗_{A⁺} N)`. -/
instance toCenterMonoidal : (toCenter A).Monoidal := by
  letI : (U).Faithful := ⟨fun h => Center.ext _ _ (Monad.Algebra.Hom.ext h)⟩
  letI : (toCenter A ⋙ U).LaxMonoidal := inferInstanceAs (V).LaxMonoidal
  letI : (toCenter A).LaxMonoidal := by
    apply laxMonoidalOfComposite (toCenter A) U (unitIso A).hom (fun M N => (tensorIso A M N).hom)
    · change ((MonObj.one (X := A) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ ((𝟙 _ ≫ MonObj.one (X := A)) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _
      simp
    · intro M N
      rw [centerForget_tensorator]
      change _ ≫ (underlyingTensorIso A M.obj N.obj).hom.f =
        𝟙 _ ≫ (μ (LocalModules.forget (centralAlgebra A).X) M N).f
      rw [Category.id_comp, LocalModules.forget_tensorator]
      exact quotient_underlyingTensorIso A M.obj N.obj
  letI : IsIso (ε (toCenter A)) := (unitIso A).isIso_hom
  letI (M N : LocalModules (centralAlgebra A).X) : IsIso (μ (toCenter A) M N) := (tensorIso A M N).isIso_hom
  exact Functor.Monoidal.ofLaxMonoidal _

/-- Descent preserves the braiding: both crossings are determined by the same
`b_{UN} : UM ⊗ UN ≅ UN ⊗ UM` before quotienting. -/
instance toCenterBraided : (toCenter A).Braided where
  braided M N := by
    apply Center.ext
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (tensorQuotient (underlying A M.obj) (underlying A N.obj))).mp
    change _ ≫ (underlyingTensorIso A M.obj N.obj).hom.f ≫ ((LocalModules.forget _).map (β_ M N).hom).f = _
    erw [quotient_underlyingTensorIso_assoc]
    change (tensorQuotient M.obj N.obj ≫ (LocalModules.forget _).map (β_ M N).hom).f =
      _ ≫ (crossing A M (underlying A N.obj)).f ≫ (underlyingTensorIso A N.obj M.obj).hom.f
    rw [LocalModules.quotient_braiding, quotient_crossing_assoc, quotient_underlyingTensorIso]
    rfl

/-- The free lift is strong monoidal, with the tensorator of free induction in `Z(C)`. -/
instance freeLocalLiftMonoidal : (freeLocalLift A).Monoidal :=
  monoidalLift (IsLocalModule (centralAlgebra A).X)
    (@Center.ofBraided C _ _ (reverseBraiding C) ⋙ (rightModuleMonad (centralAlgebra A).X).free) _

/-- The central lift of free induction preserves relative tensor products. -/
instance inductionMonoidal : (induction A).Monoidal :=
  inferInstanceAs (freeLocalLift A ⋙ toCenter A).Monoidal

/-- For the positive relative tensor product the source of central induction
carries the reverse braiding, so the generator crossing is `c_{Y,X}⁻¹`. -/
@[instance_reducible] def freeLocalLiftBraided :
    let F := freeLocalLift A
    letI := reverseBraiding C
    F.Braided := by
  let G := @Center.ofBraided C _ _ (reverseBraiding C)
  let T := rightModuleMonad (centralAlgebra A).X
  let F := freeLocalLift A
  let mon : F.Monoidal := freeLocalLiftMonoidal A
  have cross (X Y : C) := freeCotensorator_crossing (centralAlgebra A).X (G.obj X) (G.obj Y) (F.obj X).property
  letI := reverseBraiding C
  letI : G.Braided := inferInstanceAs (Center.ofBraided C).Braided
  change F.Braided
  refine { toMonoidal := mon, braided := ?_ }
  intro X Y
  apply ObjectProperty.hom_ext
  change (μ T.free (G.obj X) (G.obj Y) ≫ T.free.map (μ G X Y)) ≫ T.free.map (G.map (β_ X Y).hom) =
    localCrossing _ _ (F.obj X).property ≫ μ T.free (G.obj Y) (G.obj X) ≫ T.free.map (μ G Y X)
  rw [Category.assoc, ← Functor.map_comp, Functor.LaxBraided.braided, Functor.map_comp]
  apply (cancel_epi (Functor.OplaxMonoidal.δ T.free (G.obj X) (G.obj Y))).mp
  erw [Functor.Monoidal.δ_μ_assoc, reassoc_of% cross X Y, Functor.Monoidal.δ_μ_assoc]

/-- Free induction defines a braided tensor functor `Cʳᵉᵛ → Z(C_A⁺)`. -/
@[instance_reducible] def inductionBraided :
    let F := induction A
    letI := reverseBraiding C
    F.Braided := by
  let F := freeLocalLift A
  let H := toCenter A
  let hF := freeLocalLiftBraided A
  letI : H.Braided := toCenterBraided A
  letI := reverseBraiding C
  letI : F.Braided := hF
  exact inferInstanceAs (F ⋙ H).Braided

end CatLib.CentralCondensation
