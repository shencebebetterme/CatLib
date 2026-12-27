/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:30:10 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleCentralPair
public import CatLib.FusionCategory.Morita.BimoduleEndMultifusion
public import CatLib.FusionCategory.Witt.Products
public import CatLib.FusionCategory.NondegenerateImage

/-! # Recognition of closedness for the central pair

The two actions are linear braided actions of nondegenerate fusion
categories with centralizing images. Thus it suffices to compare the
dimensions of the centers; the equivalence used to compute the dimension
need not respect the given actions.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open FusionCenter TensorCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction linearModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2048
universe u v w
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [FusionCategory k C] [FusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory.{w,w} k C D)

local notation "B" => (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ
attribute [local instance] rightAdd centerRigid Abelian.hasFiniteBiproducts
variable [IsAlgClosed k] [CharZero k]

local instance oppositeEnd_monoidalPreadditive : MonoidalPreadditive B :=
  M.multifusion_oppositeEnd.additive

local instance oppositeEnd_monoidalLinear : MonoidalLinear k B := by
  let := M.multifusion_oppositeEnd
  exact AdmitsMultitensor.monoidalLinear

instance centerLeft_additive : M.centerLeft.Additive where
  map_add {X Y f g} := by
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    let : (MonoidalLeftAction.actionRight C m).Additive :=
      rightExactFunctor_le_additiveFunctor _ _ _ (M.leftAt m).1
    exact (MonoidalLeftAction.actionRight C m).map_add (f := f.f) (g := g.f)

instance centerLeft_linear : M.centerLeft.Linear k where
  map_smul {X Y} f c := by
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    exact (MonoidalLeftAction.actionRight C m).map_smul c f.f

instance centerRight_additive : M.centerRight.Additive where
  map_add {X Y f g} := by
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    let F := MonoidalRightAction.actionLeft D m
    let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (M.rightAt m).1
    exact F.map_add (f := f.f) (g := g.f)

instance centerRight_linear : M.centerRight.Linear k where
  map_smul {X Y} f c := by
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    let F := MonoidalRightAction.actionLeft D m
    let : F.Linear k := (M.rightAt m).2
    exact F.map_smul c f.f



/-- Dimension criterion for closedness of the canonical bimodule of endofunctors. -/
theorem centerPair_closed_of_dimension [AdmitsFusion k (Center B)]
    (hd : fusionGlobalFPDim (C := Center B) k =
      fusionGlobalFPDim (C := Center C) k * fusionGlobalFPDim (C := Center D) k) :
    IsDeligneProduct k M.centerPair := by
  let := FusionCategory.center k C
  let := FusionCategory.center k D
  let := AdmitsFusion.ofExisting k (Center C)
  let := AdmitsFusion.ofExisting k (Center D)
  have hd' := isMugerNondegenerate_center (C := D) k
  have hc := nondegenerate_reverse (isMugerNondegenerate_center (C := C) k)
  let := reverseBraiding (Center C)
  let := M.centerLeftBraided
  exact (isDeligneProduct_of_FPdimCat_eq_mul k M.centerLeft M.centerRight
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr hc)
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr hd')
    M.centerLeft_centralizes_right hd).1

/-- A tensor equivalence of centers with the center of a category of the
expected dimension suffices. No compatibility with the two actions is assumed. -/
theorem centerPair_closed_of_centerEquivalence
    {E : Type*} [Category* E] [FusionCategory k E]
    (a : IsTensorEquivalent k (Center E) (Center B))
    (hd : fusionGlobalFPDim (C := E) k =
      fusionGlobalFPDim (C := C) k * fusionGlobalFPDim (C := D) k) :
    IsDeligneProduct k M.centerPair := by
  let := FusionCategory.center k E
  let := AdmitsFusion.ofExisting k (Center E)
  let := a.isFusion
  apply M.centerPair_closed_of_dimension
  rw [← FPdimCat_eq_of_isTensorEquivalent k a, FusionCenter.globalFPDim_center k,
    FusionCenter.globalFPDim_center k, FusionCenter.globalFPDim_center k, hd, mul_pow]

/-- In particular, one may use a comparison with the center of an enveloping
Deligne product, as supplied by the double centralizer theorem. -/
theorem centerPair_closed_of_enveloping
    {E : Type*} [Category.{w} E] [FusionCategory k E]
    {J : C × Dᴹᵒᵖ ⥤ E} [J.Monoidal]
    (p : IsDeligneProduct k J)
    (a : IsTensorEquivalent k (Center E) (Center B)) :
    IsDeligneProduct k M.centerPair := by
  let := FusionCategory.reverseTensor (C := D) (k := k)
  let := AdmitsFusion.ofExisting k C
  let := AdmitsFusion.ofExisting k Dᴹᵒᵖ
  let := AdmitsFusion.ofExisting k E
  apply M.centerPair_closed_of_centerEquivalence a
  exact p.FPdimCat_eq_mul.trans (congrArg (_ * ·) (fusionGlobalFPDim_reverse k (C := D)))

/-- When right translation identifies the right tensor category with the
left dual, both central actions are equivalences after forgetting their
half-braidings. This gives closedness without any dimension hypothesis. -/
theorem centerPair_closed_of_dual [M.rightActionDual.IsEquivalence]
    (s : M.carrier) (nz : ¬ IsZero s) : IsDeligneProduct k M.centerPair := by
  let := FusionCategory.center k C
  let := FusionCategory.center k D
  let := AdmitsFusion.ofExisting k (Center C)
  let := AdmitsFusion.ofExisting k (Center D)
  let F := M.centerLeft ⋙ Center.forget B
  let G := M.centerRight ⋙ Center.forget B
  let : F.IsEquivalence := M.centralEndofunctor_isEquivalence s nz
  let : M.rightCentralEndofunctor.IsEquivalence := by
    unfold rightCentralEndofunctor
    infer_instance
  let : G.IsEquivalence :=
    inferInstanceAs (CenterOpposite.functor D ⋙ M.rightCentralEndofunctor).IsEquivalence
  have a : IsTensorEquivalent k (Center C) B :=
    ⟨F, inferInstance, IsFaithfulExactLinear.of_isEquivalence F, inferInstance⟩
  have b : IsTensorEquivalent k (Center D) B :=
    ⟨G, inferInstance, IsFaithfulExactLinear.of_isEquivalence G, inferInstance⟩
  let h := a.isFusion
  let := h.rigid.some
  let := AdmitsFusion.withDuals k B
  let := FusionCategory.center k B
  let := AdmitsFusion.ofExisting k (Center B)
  apply M.centerPair_closed_of_dimension
  rw [FPdimCat_eq_of_isTensorEquivalent k a, FPdimCat_eq_of_isTensorEquivalent k b,
    FusionCenter.globalFPDim_center k, sq]

/-- The duality step of closedness. If the endofunctor category is the
module dual over an enveloping product on any nonzero semisimple module,
the double centralizer theorem computes its center. -/
theorem centerPair_closed_of_moduleDual
    {E : Type*} [Category.{w} E] [FusionCategory k E]
    {J : C × Dᴹᵒᵖ ⥤ E} [J.Monoidal] (p : IsDeligneProduct k J)
    {A : Type*} [Category.{w} A] [Abelian A] [Linear k A] [FiniteAbelianCategory k A]
    [MonoidalLeftAction E A] [LinearModuleCategory E A k]
    (ss : ∀ a : A, IsFiniteSemisimple a) (s : A) (nz : ¬ IsZero s)
    (F : DualModuleCategory E A k ⥤ B)
    [F.Monoidal] [F.Additive] [F.Linear k] [F.IsEquivalence] :
    IsDeligneProduct k M.centerPair := by
  let d := DualModuleCategory.multifusion (C := E) k ss
  let := d.rigid
  let := d.abelian
  let := d.monoidalPreadditive
  let := DualModuleCategory.doubleDualIsEquivalence (C := E) k ss s nz
  let := DualModuleCategory.centerActionIsEquivalenceOfDoubleDual k E A
  let (X : E) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft A X) := (actionLeft_exact X).2
  let G := DualModuleCategory.centerAction E A k
  let H := FusionCenter.mapEquivalence F
  let (m : A) : (MonoidalLeftAction.actionRight E m).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (LinearModuleCategory.rightExact_right (k := k) m)
  let : H.Additive := ⟨fun {_ _ f g} => Center.ext _ _ (F.map_add (f := f.f) (g := g.f))⟩
  let : H.Linear k := ⟨fun {_ _} f c => Center.ext _ _ (F.map_smul c f.f)⟩
  apply M.centerPair_closed_of_enveloping p
  exact ⟨G ⋙ H, inferInstance, IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩

end CatLib.FiniteSemisimpleBimoduleCategory
