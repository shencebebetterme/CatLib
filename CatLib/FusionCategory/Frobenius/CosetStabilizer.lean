/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 13:13:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwoSidedOrbit

/-! # The intersection in Corollary 10.7 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TwoSided
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open FusionCenter DeligneTensorProduct InternalHochschild Local
open scoped Classical CatLib.SerreSubcategory MonoidalLeftAction
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory
  ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 4096

open scoped CatLib.Frobenius.TwoSided
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
local notation "Q" => FusionProduct ℂ C Cᴹᵒᵖ
local notation "T" => ofFusion ℂ C Cᴹᵒᵖ
local notation "I" => SimpleClass C
local notation "ss" => (IsMultifusionCategory.semisimple (C := C) (k := ℂ))

variable [Fintype (SimpleClass C)] (D E : ClosedSimpleClasses ℂ C)
    (X : C) [Simple X] (h : D.property (X ⊗ (Xᘁ : C)))

/-- The conjugate subcategory, cut out by a test on X V X*. -/
def conjugate (h : D.property (X ⊗ (Xᘁ : C))) : ClosedSimpleClasses ℂ C :=
  let t := LocalChain.preimage_tensor D.isTensor h
  ClosedSimpleClasses.ofTensorClosed ℂ (fun i => LocalChain.preimage X D.property i.rep)
    (t.of_iso (fusionUnitClassRepIso ℂ).symm t.unit) (by
      intro i j l hi hj n
      obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero n)
      let := mono_of_nonzero_from_simple hf
      exact t.of_mono f (t.tensor hi hj))

theorem conjugate_property : (conjugate D X h).property = LocalChain.preimage X D.property := by
  funext Y
  exact propext ((LocalChain.preimage_tensor D.isTensor h).iff_support ℂ Y).symm

def splitUnit (X : C) [Simple X] : Retract (𝟙_ C) ((Xᘁ : C) ⊗ X) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let := (coevaluation_mono_evaluation_epi X (Xᘁ : C) (id_nonzero X)).2
  exact LocalChain.retractEpi (ε_ X (Xᘁ : C))

def splitTranslate (Z : C) : Retract Z ((Z ⊗ (Xᘁ : C)) ⊗ X) :=
  (Retract.ofIso (ρ_ Z).symm).trans (((splitUnit X).map (tensorLeft Z)).trans
    (.ofIso (α_ Z (Xᘁ : C) X).symm))

/-- This is precisely the subcategory of summands of X* U X appearing in v3. -/
theorem conjugate_iff (Y : C) :
    (conjugate D X h).property Y ↔
      ∃ U : C, D.property U ∧ Nonempty (Retract Y ((Xᘁ : C) ⊗ U ⊗ X)) := by
  rw [conjugate_property]
  change D.property (X ⊗ Y ⊗ (Xᘁ : C)) ↔ _
  constructor
  · intro a
    let r : Retract Y ((Xᘁ : C) ⊗ X ⊗ Y) :=
      (.ofIso (λ_ Y).symm : Retract Y ((𝟙_ C) ⊗ Y)) |>.trans
        (((splitUnit X).map (tensorRight Y)).trans (.ofIso (α_ _ _ _)))
    let e := whiskerLeftIso (Xᘁ : C) (whiskerRightIso (α_ X Y (Xᘁ : C)) X)
    exact ⟨_,a,⟨r.trans (((splitTranslate X (X ⊗ Y)).map (tensorLeft (Xᘁ : C))).trans (.ofIso e))⟩⟩
  rintro ⟨U,a,⟨r⟩⟩
  let e : X ⊗ ((Xᘁ : C) ⊗ U ⊗ X) ⊗ (Xᘁ : C) ≅
      (X ⊗ (Xᘁ : C)) ⊗ U ⊗ (X ⊗ (Xᘁ : C)) :=
    whiskerLeftIso X ((α_ _ _ _) ≪≫ whiskerLeftIso (Xᘁ : C) (α_ _ _ _)) ≪≫ (α_ _ _ _).symm
  exact D.property.prop_of_retract ((r.map (tensorRight (Xᘁ : C) ⋙ tensorLeft X)).trans (.ofIso e))
    (D.isTensor.tensor h (D.isTensor.tensor a h))

abbrev intersection (h : D.property (X ⊗ (Xᘁ : C))) := conjugate D X h ⊓ E

theorem smaller_coset :
    doubleCoset D (intersection D E X h) X = component D X := by
  ext i
  rw [mem_doubleCoset,component_iff]
  constructor
  · rintro ⟨U,V,a,b,⟨r⟩⟩
    have c : (conjugate D X h).property V := fun j hj => (b j hj).1
    rw [conjugate_property] at c
    let t := ((splitTranslate X (X ⊗ V)).map (tensorLeft U))
    let e := whiskerLeftIso U (whiskerRightIso (α_ X V (Xᘁ : C)) X) ≪≫ (α_ _ _ _).symm
    exact ⟨_,D.isTensor.tensor a (show D.property (X ⊗ V ⊗ (Xᘁ : C)) from c),
      ⟨r.trans ((Retract.ofIso (α_ U X V)).trans (t.trans (.ofIso e)))⟩⟩
  rintro ⟨U,a,⟨r⟩⟩
  exact ⟨_,𝟙_ C,a,ObjectProperty.prop_unit _,⟨r.trans (.ofIso (ρ_ _).symm)⟩⟩

theorem stabilizes {U V : C} [Simple U] [Simple V] (a : D.property U)
    {f : (U ⊗ X) ⊗ V ⟶ X} (ne : f ≠ 0) : (conjugate D X h).property V := by
  let := reversePairing (semisimple_iso_doubleDual ℂ ss U).some
  let := reversePairing (semisimple_iso_doubleDual ℂ ss X).some
  let e := (Linear.homCongr ℂ (α_ U X V) (Iso.refl X)).trans
    ((tensorLeftHomLinearEquiv ℂ (X ⊗ V) (Uᘁ : C) U X).trans
      (tensorLeftHomLinearEquiv ℂ V (Xᘁ : C) X ((Uᘁ : C) ⊗ X)))
  let := mono_of_nonzero_from_simple ((map_ne_zero_iff e e.injective).mpr ne)
  exact (conjugate_iff D X h V).mpr ⟨_,D.rightDual_mem a,⟨LocalChain.retractMono (e f)⟩⟩

theorem product_le : product D (intersection D E X h) ≤ product D E := by
  intro i
  obtain ⟨⟨a,b⟩,rfl⟩ := (labels C).surjective i
  intro m
  have p := (pair_mem D (intersection D E X h) a b).mp m
  exact (pair_mem D E a b).mpr ⟨p.1,p.2.2⟩

/-- The larger projection of the internal end is already supported on
the smaller product, so the same algebra presents both inductions. -/
theorem end_supported [Fintype (SimpleClass Q)] {Z : Q} (a : ModuleInternalHom Q X X Z) :
    (product D (intersection D E X h)).property ((product D E).supportedPart Z).obj := by
  let p := (product D E).supportedPart Z
  let := (show (actionRight Q X).Additive from Functor.additive_of_preserves_binary_products _)
  rintro i ⟨f,hf⟩
  obtain ⟨⟨j,k⟩,rfl⟩ := (labels C).surjective i
  obtain ⟨hj,hk⟩ := (pair_mem D E j k).mp (p.supported _ ⟨f,hf⟩)
  have nz : f ≫ p.ι ≠ 0 := fun e => hf ((cancel_mono p.ι).mp (by rw [e,zero_comp]))
  let g := ModuleInternalHom.actingHomLinearEquiv ℂ a (labels C (j,k)).rep
  let e := (actionRight Q X).mapIso (labelIso j k) ≪≫ act j.rep k.rep X
  let t := g.trans (Linear.homCongr ℂ e (Iso.refl X))
  have hv := stabilizes D X h ((D.simple_rep _).mpr hj) ((map_ne_zero_iff t t.injective).mpr nz)
  exact (pair_mem _ _ _ _).mpr ⟨hj,((conjugate D X h).simple_rep k).mp hv,hk⟩

end CatLib.Frobenius.TwoSided
