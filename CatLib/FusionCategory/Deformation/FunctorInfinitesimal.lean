/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:27:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import CatLib.FusionCategory.Deformation.FunctorCochains
public import CatLib.FusionCategory.Deformation.FunctorFirstOrder

/-! # First-order deformations of a tensor functor

Keep the underlying functor fixed and vary the comparison maps in
`D[ε]/(ε²)`. Reduction modulo `ε` fixes the tensorator and hence also the
unit. The equations for an actual strong monoidal structure give exactly
the two-cocycle condition in tensorator coordinates.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal FirstOrder
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive D] [MonoidalPreadditive D] (F : C ⥤ D) [F.Monoidal]

/-- The underlying functor lifted by `f ↦ f + ε 0`. -/
abbrev constantLift := F ⋙ inclusion D

/-- A strong monoidal structure on the fixed lift reducing to the given
tensorator. Its unit comparison is allowed to vary. -/
structure TensorDeformation where
  /-- The two comparison isomorphisms with naturality, associativity and units. -/
  core : (constantLift F).CoreMonoidal
  /-- The constant term of every tensor comparison is the prescribed `μ`. -/
  reduces (X Y : C) : base (core.μIso X Y).hom = μ F X Y

namespace TensorDeformation
variable {F}

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive D] [F.Monoidal] in
@[simp] theorem constantLift_obj (X : C) : ((constantLift F).obj X).obj = F.obj X := rfl

/-- The reduction fixes the unit because the unit is determined by `μ`. -/
theorem reduces_unit (d : TensorDeformation F) : base d.core.εIso.hom = ε F := by
  let I := 𝟙_ C
  let : (tensorRight (F.obj I)).Faithful := Functor.Faithful.of_iso
    ((rightUnitorNatIso D).symm ≪≫ (tensoringRight D).mapIso (Functor.Monoidal.εIso F))
  apply (tensorRight (F.obj I)).map_injective
  change base d.core.εIso.hom ▷ F.obj I = ε F ▷ F.obj I
  apply (cancel_mono (μ F I I ≫ F.map (λ_ I).hom)).mp
  rw [← left_unitality]
  simpa only [base_comp, base_leftUnitor, base_whiskerRight, d.reduces,
    constantLift, Functor.comp_map, base_inclusion] using! congrArg base (d.core.left_unitality I).symm

/-- The `ε`-coefficient of a lifted tensorator is natural in both variables. -/
def variation (d : TensorDeformation F) : TwoCochain F where
  app X := {
    app Y := tangent (d.core.μIso X Y).hom
    naturality := by
      intro Y Z g
      simpa only [tangent_comp, tangent_whiskerLeft, base_whiskerLeft, constantLift,
        Functor.comp_map, tangent_inclusion, base_inclusion, MonoidalPreadditive.whiskerLeft_zero,
        Limits.zero_comp, Limits.comp_zero, add_zero, zero_add] using!
          congrArg tangent (d.core.μIso_hom_natural_right X g) }
  naturality := by
    intro X Y f
    ext Z
    simpa only [tangent_comp, tangent_whiskerRight, base_whiskerRight, constantLift,
      Functor.comp_map, tangent_inclusion, base_inclusion, MonoidalPreadditive.zero_whiskerRight,
      Limits.zero_comp, Limits.comp_zero, add_zero, zero_add] using!
        congrArg tangent (d.core.μIso_hom_natural_left f Z)

@[simp] theorem variation_atPair (d : TensorDeformation F) (X Y : C) :
    d.variation.atPair X Y = tangent (d.core.μIso X Y).hom := rfl

variable (k : Type*) [CommRing k] [Linear k D] [MonoidalLinear k D]

/-- Linearizing the associativity hexagon gives `d₂ t = 0`. -/
theorem variation_closed (d : TensorDeformation F) : d₂ F k d.variation = 0 := by
  ext X Y Z
  change (((d₂ F k d.variation).app X).app Y).app Z = 0
  rw [d₂_app]
  apply sub_eq_zero.mpr
  simpa only [tangent_comp, base_comp, tangent_associator, base_associator,
    tangent_whiskerLeft, tangent_whiskerRight, base_whiskerLeft, base_whiskerRight,
    d.reduces, variation_atPair, constantLift, Functor.comp_map, tangent_inclusion,
    base_inclusion, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add,
    Preadditive.add_comp, Category.assoc] using! congrArg tangent (d.core.associativity X Y Z).symm

/-- The cocycle extracted from `μ + εt`. -/
def cocycle (d : TensorDeformation F) : TwoCocycles F k := ⟨d.variation, d.variation_closed k⟩

/-- Integrate any closed cochain to first order. An invertible tensorator
`μ + εt` determines a unique compatible unit by the unit comparison theorem. -/
def deform (t : TwoCocycles F k) : TensorDeformation F := by
  let m : ∀ X Y : C, (constantLift F).obj X ⊗ (constantLift F).obj Y ≅
      (constantLift F).obj (X ⊗ Y) :=
    fun X Y => liftIso (Functor.Monoidal.μIso F X Y) (t.val.atPair X Y)
  have hm (X Y : C) : base (m X Y).hom = μ F X Y := rfl
  have ht (X Y : C) : tangent (m X Y).hom = t.val.atPair X Y := rfl
  refine ⟨coreMonoidalOfAssociativity (constantLift F)
    (liftIso (Functor.Monoidal.εIso F) 0) m ?_ ?_, hm⟩
  · intro X Y X' Y' f g
    apply ext_hom
    · simpa only [base_comp, base_tensor, hm, constantLift, Functor.comp_map, base_inclusion]
        using! μ_natural F f g
    · simpa only [tangent_comp, tangent_tensor, base_tensor, ht, constantLift,
        Functor.comp_map, tangent_inclusion, base_inclusion, MonoidalPreadditive.zero_tensor,
        MonoidalPreadditive.tensor_zero, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
        using! t.val.natural f g
  · intro X Y Z
    apply ext_hom
    · simpa only [base_comp, base_associator, base_whiskerLeft, base_whiskerRight, hm,
        constantLift, Functor.comp_map, base_inclusion] using! associativity F X Y Z
    · have hc : (((d₂ F k t.val).app X).app Y).app Z = 0 :=
        NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app t.property X) Y) Z
      rw [d₂_app, sub_eq_zero] at hc
      simpa only [tangent_comp, base_comp, tangent_associator, base_associator,
        tangent_whiskerLeft, tangent_whiskerRight, base_whiskerLeft, base_whiskerRight,
        hm, ht, constantLift, Functor.comp_map, tangent_inclusion, base_inclusion,
        Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, Preadditive.add_comp,
        Category.assoc] using! hc.symm

@[simp] theorem cocycle_deform (t : TwoCocycles F k) : (deform k t).cocycle k = t := by
  apply Subtype.ext
  ext X Y
  rfl

omit [Linear k D] [MonoidalLinear k D] in
/-- The natural variation determines the entire monoidal structure,
including the inverses and unit comparison. -/
@[ext] theorem ext {x y : TensorDeformation F} (h : x.variation = y.variation) : x = y := by
  have hm (X Y : C) : (x.core.μIso X Y).hom = (y.core.μIso X Y).hom :=
    ext_hom ((x.reduces X Y).trans (y.reduces X Y).symm)
      (NatTrans.congr_app (NatTrans.congr_app h X) Y)
  have hu : x.core.εIso = y.core.εIso := by
    apply Iso.ext
    have hh := @unit_of_tensor_unit _ _ _ _ _ _ _ _ x.core.toLaxMonoidal y.core.toMonoidal
      (𝟙 (constantLift F)) inferInstance (by
        change (x.core.μIso _ _).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (y.core.μIso _ _).hom
        simp [hm])
    change x.core.εIso.hom ≫ 𝟙 _ = y.core.εIso.hom at hh
    rwa [Category.comp_id] at hh
  have hμ : x.core.μIso = y.core.μIso := funext fun X => funext fun Y => Iso.ext (hm X Y)
  rcases x with ⟨⟨_, _, _, _, _, _, _⟩, _⟩
  rcases y with ⟨⟨_, _, _, _, _, _, _⟩, _⟩
  cases hu
  cases hμ
  rfl

@[simp] theorem deform_cocycle (d : TensorDeformation F) : deform k (d.cocycle k) = d :=
  ext (congrArg Subtype.val (cocycle_deform k (d.cocycle k)))

/-- Before taking gauges, the full space of lifts is in bijection with `ker d₂`. -/
def cocycleEquiv : TensorDeformation F ≃ TwoCocycles F k where
  toFun := cocycle k
  invFun := deform k
  left_inv := deform_cocycle k
  right_inv := cocycle_deform k

/-- The coefficient of `ε` in a change of coordinates is a natural transformation. -/
def gaugeTangent (e : constantLift F ≅ constantLift F) : F ⟶ F where
  app X := tangent (e.hom.app X)
  naturality := by
    intro X Y f
    simpa only [tangent_comp, constantLift, Functor.comp_map, tangent_inclusion,
      base_inclusion, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add] using!
      congrArg tangent (e.hom.naturality f)

/-- Every `a : F ⟶ F` exponentiates to the gauge `1 + εa`. -/
def infinitesimalIso (a : F ⟶ F) : constantLift F ≅ constantLift F :=
  NatIso.ofComponents (fun X => liftIso (Iso.refl (F.obj X)) (a.app X)) (by
    intro X Y f
    apply ext_hom
    · change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
      simp
    · change (0 : F.obj X ⟶ F.obj Y) ≫ 𝟙 (F.obj Y) + F.map f ≫ a.app Y =
        a.app X ≫ F.map f + 𝟙 (F.obj X) ≫ (0 : F.obj X ⟶ F.obj Y)
      simp)

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive D] [F.Monoidal] in
@[simp] theorem gaugeTangent_infinitesimalIso (a : F ⟶ F) :
    gaugeTangent (infinitesimalIso a) = a := by ext; rfl

/-- A monoidal natural isomorphism for the two specified monoidal structures.
Both live on the same underlying functor, so we pass the instances explicitly. -/
abbrev Intertwines (x y : TensorDeformation F) (e : constantLift F ≅ constantLift F) :=
  @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom x.core.toLaxMonoidal y.core.toLaxMonoidal

/-- Two deformations are gauge equivalent if there is a monoidal natural
isomorphism between them reducing to the identity. -/
def Gauge (x y : TensorDeformation F) : Prop :=
  ∃ e : constantLift F ≅ constantLift F, (∀ X, base (e.hom.app X) = 𝟙 (F.obj X)) ∧
    x.Intertwines y e

/-- A gauge `1 + εa` intertwines `μ + εt` and `μ + εu` exactly if `d₁ a = t - u`.
Compatibility with the unit follows from the tensor comparison. -/
theorem intertwines_iff (x y : TensorDeformation F) (e : constantLift F ≅ constantLift F)
    (he : ∀ X, base (e.hom.app X) = 𝟙 (F.obj X)) :
    x.Intertwines y e ↔ d₁ F k (gaugeTangent e) = x.variation - y.variation := by
  constructor
  · intro h
    ext X Y
    have ht : (x.core.μIso X Y).hom ≫ e.hom.app (X ⊗ Y) =
        (e.hom.app X ⊗ₘ e.hom.app Y) ≫ (y.core.μIso X Y).hom := h.tensor X Y
    rw [d₁_app, NatTrans.app_sub, NatTrans.app_sub, sub_eq_sub_iff_add_eq_add]
    simpa only [tangent_comp, tangent_tensor, base_tensor, x.reduces, y.reduces,
      he, constantLift_obj, obj_tensor, tensorHom_id, id_tensorHom, id_whiskerRight,
        Category.comp_id, Category.id_comp]
      using! (congrArg tangent ht).symm
  · intro h
    refine @isMonoidal_of_tensor _ _ _ _ _ _ _ _ x.core.toLaxMonoidal y.core.toMonoidal
      e.hom inferInstance ?_
    intro X Y
    change (x.core.μIso X Y).hom ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ (y.core.μIso X Y).hom
    apply ext_hom
    · simp only [base_comp, base_tensor, x.reduces, y.reduces, he, constantLift_obj, obj_tensor, tensorHom_id,
        id_whiskerRight, Category.comp_id, Category.id_comp]
    · have ht := NatTrans.congr_app (NatTrans.congr_app h X) Y
      rw [d₁_app, NatTrans.app_sub, NatTrans.app_sub, sub_eq_sub_iff_add_eq_add] at ht
      simpa only [tangent_comp, tangent_tensor, base_tensor, x.reduces, y.reduces,
        he, constantLift_obj, obj_tensor, tensorHom_id, id_tensorHom, id_whiskerRight,
        Category.comp_id, Category.id_comp]
        using! ht.symm

/-- The actual monoidal gauge relation is the coboundary relation on variations. -/
theorem gauge_iff (x y : TensorDeformation F) :
    x.Gauge y ↔ ∃ a : F ⟶ F, d₁ F k a = x.variation - y.variation := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨_, (intertwines_iff k x y e he).mp h⟩
  · rintro ⟨a, ha⟩
    refine ⟨infinitesimalIso a, fun _ => rfl,
      (intertwines_iff k x y _ (fun _ => rfl)).mpr ?_⟩
    rwa [gaugeTangent_infinitesimalIso]

/-- The Davydov–Yetter class of a first-order deformation. -/
def deformationClass (x : TensorDeformation F) : H2 F k := classOf F k (x.cocycle k)

theorem class_eq_iff_gauge (x y : TensorDeformation F) :
    x.deformationClass k = y.deformationClass k ↔ x.Gauge y :=
  (classOf_eq_iff F k _ _).trans (gauge_iff k x y).symm

theorem surjective_deformationClass :
    Function.Surjective (deformationClass (F := F) k) := by
  intro z
  obtain ⟨t, rfl⟩ := surjective_classOf F k z
  exact ⟨deform k t, by rw [deformationClass, cocycle_deform]⟩

/-- Gauge equivalence on genuine first-order tensor functors. -/
def gaugeSetoid : Setoid (TensorDeformation F) where
  r := Gauge
  iseqv := by
    constructor
    · intro x
      exact (class_eq_iff_gauge k x x).mp rfl
    · intro x y h
      exact (class_eq_iff_gauge k y x).mp ((class_eq_iff_gauge k x y).mpr h).symm
    · intro x y z h g
      exact (class_eq_iff_gauge k x z).mp (((class_eq_iff_gauge k x y).mpr h).trans
        ((class_eq_iff_gauge k y z).mpr g))

/-- Infinitesimal deformations of a fixed strong monoidal functor modulo
monoidal natural isomorphisms reducing to the identity are classified by `H²(F)`. -/
def classEquiv : Quotient (gaugeSetoid (F := F) k) ≃ H2 F k := by
  refine Equiv.ofBijective (Quotient.lift (deformationClass k)
    (fun x y h => (class_eq_iff_gauge k x y).mpr h)) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun a b h => Quotient.sound ((class_eq_iff_gauge k a b).mp h)
  · intro z
    obtain ⟨x, hx⟩ := surjective_deformationClass (F := F) k z
    exact ⟨⟦x⟧, hx⟩

/-- If `H²(F) = 0`, every pair of first-order deformations is gauge equivalent. -/
theorem rigidity_of_subsingleton_H2 [Subsingleton (H2 F k)] (x y : TensorDeformation F) :
    x.Gauge y := (class_eq_iff_gauge k x y).mp (Subsingleton.elim _ _)

end TensorDeformation
end CatLib.DavydovYetter
