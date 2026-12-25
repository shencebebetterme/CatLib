/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:24:07 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Derivation
public import CatLib.TensorCategory.DavydovYetter.DegreeZero
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Inner derivations of a monoidal functor

Left and right insertion of an endomorphism of the unit can differ.
Their difference has the GHS sign, opposite to the first coboundary.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]

local notation "J" => 𝟙_ (RelativeCenter F)

/-- The difference between left and right insertion, with both unitors. -/
def inner (F : C ⥤ D) : ((𝟙_ D) ⟶ (𝟙_ D)) →ₗ[k] (F ⟶ F) where
  toFun f := {
    app X := ((λ_ _).inv ≫ f ▷ F.obj X ≫ (λ_ _).hom) -
      ((ρ_ _).inv ≫ F.obj X ◁ f ≫ (ρ_ _).hom)
    naturality X Y g := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp,
        leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
        whisker_exchange_assoc, ← whisker_exchange_assoc (F.map g) f,
        leftUnitor_naturality, rightUnitor_naturality]
      simp only [assoc] }
  map_add' f g := by
    ext X
    simp [Preadditive.add_comp, Preadditive.comp_add, add_sub_add_comm]
  map_smul' r f := by
    ext X
    simp [smul_sub]

theorem naturalOne_inner (f : 𝟙_ D ⟶ 𝟙_ D) :
    (naturalOne k (inner k F f)).val =
      -differential (J) (J) (degreeZero k (J) (J) f).val := by
  funext ⟨X, u⟩
  cases u
  change _ = -differential (J) (J) (degreeZero k (J) (J) f).val (X, PUnit.unit)
  rw [degreeZero_d, ← Preadditive.neg_comp, neg_sub, unit_cross]
  change (𝟙_ D) ◁ ((λ_ _).inv ≫ f ▷ F.obj X ≫ (λ_ _).hom -
      (ρ_ _).inv ≫ F.obj X ◁ f ≫ (ρ_ _).hom) ≫ (ρ_ _).inv = _
  rw [← cancel_mono ((ρ_ ((𝟙_ D) ⊗ F.obj X)).hom ≫ (λ_ _).hom), assoc,
    Iso.inv_hom_id_assoc, leftUnitor_naturality, Preadditive.comp_sub,
    Preadditive.sub_comp, Preadditive.sub_comp]
  apply congrArg₂ Sub.sub <;> monoidal

variable [LeftRigidCategory C] [RightRigidCategory D] (p : HopfDouble.Relative F)

theorem inner_d (f : 𝟙_ D ⟶ 𝟙_ D) :
    naturalOne k (inner k F f) = -d k p (J) (J) 0 (degreeZero k (J) (J) f) := by
  apply Subtype.ext
  rw [naturalOne_inner, ← d_apply]
  rfl

include p in
theorem inner_mem_ker (f : 𝟙_ D ⟶ 𝟙_ D) :
    inner k F f ∈ LinearMap.ker (d₁ F k) := by
  rw [← naturalOne_mem_cycles k p, inner_d k p]
  apply Submodule.neg_mem
  exact congrArg (fun g : term k (J) (J) 0 ⟶ term k (J) (J) 2 =>
    g (degreeZero k (J) (J) f)) (square k p (J) (J) 0)

/-- The submodule of inner derivations depends only on the functor. -/
def innerDerivations (F : C ⥤ D) [F.Monoidal] : Submodule k (LinearMap.ker (d₁ F k)) :=
  (LinearMap.range (inner k F)).comap (LinearMap.ker (d₁ F k)).subtype

omit [LeftRigidCategory C] [RightRigidCategory D] in
theorem mem_innerDerivations (a : LinearMap.ker (d₁ F k)) :
    a ∈ innerDerivations k F ↔ ∃ f : 𝟙_ D ⟶ 𝟙_ D, ∀ X : C,
      (λ_ _).inv ≫ f ▷ F.obj X ≫ (λ_ _).hom -
        (ρ_ _).inv ≫ F.obj X ◁ f ≫ (ρ_ _).hom = a.val.app X := by
  change (∃ f, inner k F f = a.val) ↔ _
  exact exists_congr fun _ => ⟨fun e X => congrArg (fun t : F ⟶ F => t.app X) e,
    fun e => NatTrans.ext (funext e)⟩

/-- Send a derivation to its cohomology class. -/
def derivationClass : LinearMap.ker (d₁ F k) →ₗ[k] (complex k p (J) (J)).homology 1 :=
  (classOf k p (J) (J) 1).comp (derivationEquiv k p).toLinearMap

theorem derivationClass_ker : LinearMap.ker (derivationClass k p) = innerDerivations k F := by
  ext a
  change classOf k p (J) (J) 1 (derivationEquiv k p a) = 0 ↔ ∃ f, inner k F f = a.val
  refine (CochainOf.succ_classOf_eq_zero _ (square k p (J) (J)) 0 (derivationEquiv k p a)).trans ?_
  change (∃ t, d k p (J) (J) 0 t = naturalOne k a.val) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨f, rfl⟩ := (degreeZero k (J) (J)).surjective t
    refine ⟨-f, (naturalOne_bijective k).injective ?_⟩
    rw [inner_d k p, map_neg, map_neg, neg_neg, ht]
  · rintro ⟨f, hf⟩
    exact ⟨-(degreeZero k (J) (J) f), by rw [← hf, inner_d k p, map_neg]⟩

/-- GHS Remark 3.7, with no scalar-unit or simplicity assumption. -/
def derivationQuotientEquiv :
    ((LinearMap.ker (d₁ F k)) ⧸ innerDerivations k F) ≃ₗ[k]
      (complex k p (J) (J)).homology 1 :=
  (Submodule.quotEquivOfEq _ _ (derivationClass_ker k p).symm).trans
    ((derivationClass k p).quotKerEquivOfSurjective
      ((classOf_surjective k p (J) (J) 1).comp (derivationEquiv k p).surjective))

theorem derivationQuotientEquiv_mk (a : LinearMap.ker (d₁ F k)) :
    derivationQuotientEquiv k p (Submodule.Quotient.mk a) =
      classOf k p (J) (J) 1 (derivationEquiv k p a) := rfl

end CatLib.DavydovYetter.Bar
