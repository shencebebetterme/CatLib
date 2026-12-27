/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:30:10 +08:00
-/
module

public import CatLib.FusionCategory.Center.DeligneMultifusion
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
    [MultifusionCategory k C] [MultifusionCategory k D]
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

variable (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (nc : ¬ IsZero (𝟙_ C)) (nd : ¬ IsZero (𝟙_ D))

include hc hd nc nd

/-- Dimension criterion for closedness of the canonical bimodule of endofunctors. -/
theorem centerPair_closed_of_dimension [AdmitsFusion k (Center B)]
    (dim : fusionGlobalFPDim (C := Center B) k =
      fusionGlobalFPDim (C := Center C) k * fusionGlobalFPDim (C := Center D) k) :
    IsDeligneProduct k M.centerPair := by
  obtain ⟨_, hc'⟩ := fusion_center_of_indecomposable k hc ⟨_, nc⟩
  obtain ⟨_, hd'⟩ := fusion_center_of_indecomposable k hd ⟨_, nd⟩
  let := AdmitsFusion.ofExisting k (Center C)
  let := AdmitsFusion.ofExisting k (Center D)
  have hn := nondegenerate_reverse hc'
  let := reverseBraiding (Center C)
  let := M.centerLeftBraided
  exact (isDeligneProduct_of_FPdimCat_eq_mul k M.centerLeft M.centerRight
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr hn)
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr hd')
    M.centerLeft_centralizes_right dim).1

/-- Closedness follows from a comparison with the center of an enveloping
Deligne product, as supplied by the double centralizer theorem. -/
theorem centerPair_closed_of_enveloping
    {E : Type*} [Category.{w} E] [MultifusionCategory k E]
    {J : C × Dᴹᵒᵖ ⥤ E} [J.Monoidal]
    (p : IsDeligneProduct k J)
    (a : IsTensorEquivalent k (Center E) (Center B)) :
    IsDeligneProduct k M.centerPair := by
  let := MultifusionCategory.reverseTensor k D
  have n : ¬ IsZero (𝟙_ Dᴹᵒᵖ) :=
    fun h => nd ((unmopFunctor D).map_isZero h)
  have ne : ¬ IsZero (J.obj (𝟙_ C, 𝟙_ Dᴹᵒᵖ)) := by
    rw [IsZero.iff_id_eq_zero]
    exact p.id_ne_zero (mt (IsZero.iff_id_eq_zero _).mpr nc)
      (mt (IsZero.iff_id_eq_zero _).mpr n)
  let := (fusion_center_of_indecomposable k (p.indecomposable hc hd.reverse) ⟨_, ne⟩).1
  let := AdmitsFusion.ofExisting k (Center E)
  let := a.isFusion
  apply M.centerPair_closed_of_dimension hc hd nc nd
  rw [← FPdimCat_eq_of_isTensorEquivalent k a, p.globalFPDim_center_mul k hc hd.reverse nc n,
    globalFPDim_center_reverse k hd nd]

/-- The duality step of closedness. If the endofunctor category is the
module dual over an enveloping product on any nonzero semisimple module,
the double centralizer theorem computes its center. -/
theorem centerPair_closed_of_moduleDual
    {E : Type*} [Category.{w} E] [MultifusionCategory k E]
    {J : C × Dᴹᵒᵖ ⥤ E} [J.Monoidal] (p : IsDeligneProduct k J)
    {A : Type*} [Category.{w} A] [Abelian A] [Linear k A] [FiniteAbelianCategory k A]
    [MonoidalLeftAction E A] [LinearModuleCategory E A k]
    (ss : ∀ a : A, IsFiniteSemisimple a) (s : A) (nz : ¬ IsZero s)
    (F : DualModuleCategory E A k ⥤ B)
    [F.Monoidal] [F.Additive] [F.Linear k] [F.IsEquivalence] :
    IsDeligneProduct k M.centerPair := by
  let d := DualModuleCategory.multifusionOfSemisimple (C := E) k ss
  let := d.rigid
  let := d.abelian
  let := d.monoidalPreadditive
  let := MultifusionCategory.reverseTensor k D
  let he := p.indecomposable hc hd.reverse
  let := DualModuleCategory.doubleDualIsEquivalenceOfFaithful k (he.faithful k s nz)
  let := DualModuleCategory.centerActionIsEquivalenceOfDoubleDual k E A
  let (X : E) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft A X) := (actionLeft_exact X).2
  let G := DualModuleCategory.centerAction E A k
  let H := FusionCenter.mapEquivalence F
  let (m : A) : (MonoidalLeftAction.actionRight E m).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (LinearModuleCategory.rightExact_right (k := k) m)
  let : H.Additive := ⟨fun {_ _ f g} => Center.ext _ _ (F.map_add (f := f.f) (g := g.f))⟩
  let : H.Linear k := ⟨fun {_ _} f c => Center.ext _ _ (F.map_smul c f.f)⟩
  apply M.centerPair_closed_of_enveloping hc hd nc nd p
  exact ⟨G ⋙ H, inferInstance, IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩

end CatLib.FiniteSemisimpleBimoduleCategory
