/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:43:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InductionComponent

/-! # Restricting the induced module functor to the original component -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking.Induction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FusionCenter BlockMorita
open TwoCategory TwoCategory.ModCat LocalBlock
open scoped Classical MonoidalLeftAction CatLib.Frobenius.LocalBlock CatLib.SerreSubcategory
attribute [local instance] blockFusion Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {E : ClosedSimpleClasses ℂ C} {N : Modules C} {J : N} [Simple J] {H : C}
    (R : Induction E N J H) (a : ModuleInternalHom C J J H)


omit [Simple J] in
private theorem detects_zero (L : modulesOver R.B) [Simple R.F]
    (h : IsZero (R.G.obj.toFunctor.obj L)) : IsZero L := by
  let I := R.link.src.objects.functor ⋙ (block R.link.u R.link.v).ι
  let O := R.link.tgt.objects.functor ⋙ (block R.link.u R.link.w).ι
  have hh : IsZero (O.obj (R.G.obj.toFunctor.obj L)) := by
    rw [IsZero.iff_id_eq_zero, ← O.map_id, (IsZero.iff_id_eq_zero _).mp h, O.map_zero]
  have z : IsZero (I.obj L ⊗ R.F.obj) := hh.of_iso (R.link.value R.G L).symm
  apply (IsZero.iff_id_eq_zero L).mpr
  apply I.map_injective
  rw [I.map_id, I.map_zero]
  apply tensor_injective R.F (R.link.src.image_block L).2
  exact z.eq_of_src _ _

theorem faithful : R.G.obj.toFunctor.Faithful := by
  let G := R.G.obj.toFunctor
  let : G.Additive := rightExactFunctor_le_additiveFunctor _ _ _ R.G.property.1
  let (L : modulesOver R.B) := projective_of_semisimple (modulesOver R.B).semisimple L
  obtain ⟨lim,colim⟩ := exact_of_all_projective G
  exact faithful_of_detects_zero G (fun L => R.detects_zero L)

include a in
/-- The actual module functor, restricted to the E-component of the
regular module, is fully faithful. -/
theorem full_on_component {L K : modulesOver R.B} (hl : InComponent E R.regularObject L)
    (hk : InComponent E R.regularObject K) :
    Function.Bijective (R.G.obj.toFunctor.map (X := L) (Y := K)) := by
  let := SimpleClass.fintype ℂ (Block R.link.u R.link.u)
  obtain ⟨T,ht,⟨p⟩⟩ := R.diagonal a
  have ht' (W : C) : T.property (R.link.src.base.functor.obj W) ↔ E.property W := by
    rw [R.link.base_eq]
    exact ht W
  let I := R.link.src.objects.functor ⋙ (block R.link.u R.link.v).ι
  let O := R.link.tgt.objects.functor ⋙ (block R.link.u R.link.w).ι
  let G := R.G.obj.toFunctor
  let : G.Additive := rightExactFunctor_le_additiveFunctor _ _ _ R.G.property.1
  let : G.Linear ℂ := R.G.property.2
  let : G.Faithful := R.faithful
  let f := LinearEquiv.ofBijective (I.mapLinearMap ℂ (X := L) (Y := K))
    ((Functor.FullyFaithful.ofFullyFaithful I).map_bijective _ _)
  let g := LinearEquiv.ofBijective (O.mapLinearMap ℂ (X := G.obj L) (Y := G.obj K))
    ((Functor.FullyFaithful.ofFullyFaithful O).map_bijective _ _)
  let t := LinearEquiv.ofBijective ((tensorRight R.F.obj).mapLinearMap ℂ
    (X := I.obj L) (Y := I.obj K)) (orbit_bijective R.F T R.X R.Y R.product p
      ((R.link.src.component_iff E T ht' _ L).mpr hl)
      ((R.link.src.component_iff E T ht' _ K).mpr hk))
  have d : Module.finrank ℂ (L ⟶ K) = Module.finrank ℂ (G.obj L ⟶ G.obj K) :=
    f.finrank_eq.trans (t.finrank_eq.trans
      ((Linear.homCongr ℂ (R.link.value R.G L) (R.link.value R.G K)).finrank_eq.symm.trans
        g.finrank_eq.symm))
  exact ⟨G.map_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := G.mapLinearMap ℂ) d).mp G.map_injective⟩

omit [Simple J] in
private def translate (Z : C) :
    Z ⊙ₗ J ≅ R.G.obj.toFunctor.obj (Z ⊙ₗ R.regularObject) :=
  (actionLeft N Z).mapIso R.generator.symm ≪≫ Functor.LeftLinear.μₗIso _ _ _

omit [Simple J] in
theorem maps_component {L : modulesOver R.B} (h : InComponent E R.regularObject L) :
    InComponent E J (R.G.obj.toFunctor.obj L) := by
  obtain ⟨Z,hz,⟨r⟩⟩ := h
  exact ⟨Z,hz,⟨(r.map R.G.obj.toFunctor).trans (.ofIso (R.translate Z).symm)⟩⟩

include a in
/-- Essential surjectivity on the entire E-component. Lift the
idempotent cutting K out of a translate, then split it in C_B. -/
theorem component_image (K : N) :
    InComponent E J K ↔ ∃ L : modulesOver R.B, InComponent E R.regularObject L ∧
      Nonempty (R.G.obj.toFunctor.obj L ≅ K) := by
  let G := R.G.obj.toFunctor
  constructor
  · rintro ⟨Z,hz,⟨r⟩⟩
    let X := Z ⊙ₗ R.regularObject
    let p : Retract K (G.obj X) := r.trans (Retract.ofIso (R.translate Z))
    have hx : InComponent E R.regularObject X := ⟨Z,hz,⟨Retract.refl _⟩⟩
    obtain ⟨b,hb⟩ := (R.full_on_component a hx hx).2 (p.r ≫ p.i)
    have idm : b ≫ b = b := (R.full_on_component a hx hx).1 (by simp [hb])
    obtain ⟨L,i,q,iq,qi⟩ := IsIdempotentComplete.idempotents_split X b idm
    have ri : G.map q ≫ G.map i = p.r ≫ p.i := by rw [← G.map_comp, qi, hb]
    have ir : G.map i ≫ G.map q = 𝟙 _ := by rw [← G.map_comp, iq, G.map_id]
    refine ⟨L,⟨Z,hz,⟨⟨i,q,iq⟩⟩⟩,⟨⟨G.map i ≫ p.r,p.i ≫ G.map q,?_,?_⟩⟩⟩
    · rw [Category.assoc, ← Category.assoc p.r, ← ri]
      simp only [Category.assoc, ir, Category.comp_id]
      rfl
    · simp [Category.assoc, reassoc_of% ri]
  rintro ⟨L,h,⟨e⟩⟩
  obtain ⟨Z,hz,⟨r⟩⟩ := R.maps_component h
  exact ⟨Z,hz,⟨(Retract.ofIso e.symm).trans r⟩⟩

omit [Simple J] in
/-- The restricted component in the induced category is exactly
the full subcategory of B-modules with carrier in E. -/
theorem carrier_iff (L : RightModules R.B.X) :
    InComponent E R.regularObject L ↔ E.property L.A := by
  constructor
  · rintro ⟨Z,hz,⟨r⟩⟩
    let t := r.map (rightModuleMonad R.B.X).forget
    let : Mono t.i := ⟨fun _ _ e => by
      simpa only [Category.assoc,t.retract,Category.comp_id] using e =≫ t.r⟩
    have hb := E.isTensor.of_iso R.projected.symm (E.supportedPart H).supported
    exact E.property.prop_of_mono t.i (ObjectProperty.prop_tensor hz hb)
  intro h
  let := R.reg
  let := projective_of_semisimple (semisimple_of_simple_regular ℂ R.B.X) L
  let f := RightModules.actionMap L
  let : Epi f := RightModules.actionMap_epi L
  exact ⟨L.A,h,⟨⟨Projective.factorThru (𝟙 L) f, f, Projective.factorThru_comp _ _⟩⟩⟩

/-- Restriction of the actual induced functor to the two components. -/
def restriction :
    ObjectProperty.FullSubcategory (InComponent E R.regularObject) ⥤
    ObjectProperty.FullSubcategory (InComponent E J) :=
  ObjectProperty.lift (InComponent E J) (ObjectProperty.ι (InComponent E R.regularObject) ⋙
    R.G.obj.toFunctor) fun L => R.maps_component L.property

include a in
theorem restriction_equivalence : R.restriction.IsEquivalence := by
  let P : ObjectProperty (modulesOver R.B).carrier := InComponent E R.regularObject
  let Q : ObjectProperty N.carrier := InComponent E J
  let : R.restriction.Full := ⟨by
    intro X Y f
    obtain ⟨g,hg⟩ := (R.full_on_component a X.property Y.property).2 f.hom
    exact ⟨P.homMk g,Q.hom_ext hg⟩⟩
  let : R.restriction.Faithful := ⟨by
    intro X Y f g h
    exact P.hom_ext ((R.full_on_component a X.property Y.property).1 (congrArg (fun t => t.hom) h))⟩
  let : R.restriction.EssSurj := ⟨by
    intro K
    obtain ⟨L,hL,⟨e⟩⟩ := (R.component_image a _).mp K.property
    exact ⟨⟨L,hL⟩,⟨Q.isoMk e⟩⟩⟩
  exact {}

end CatLib.Frobenius.Linking.Induction
