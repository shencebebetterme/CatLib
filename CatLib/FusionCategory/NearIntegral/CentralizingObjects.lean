/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:06:16 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Basic
public import CatLib.FusionCategory.Center.DominantPair
public import CatLib.FusionCategory.ProjectiveCentralizer
public import CatLib.FusionCategory.Center.DualMultiplicity

/-! # Detecting a braiding from two central objects

The two objects need only contain the exceptional simple on restriction.
There is no integrality hypothesis on the dimension of the ambient category.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts FusionCategory.center
  BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {ρ : SimpleClass C}
    (h : IsNearIntegralAt k ρ)
include h

theorem dominant_of_exceptional (E : ClosedSimpleClasses k (Center C)) {X : Center C}
    (hx : E.property X) (f : ρ.rep ⟶ X.1) [Mono f] :
    IsDominant (E.property.ι ⋙ Center.forget C) := by
  let := SimpleClass.fintype k (Center C)
  let := E.fusionCategory
  let F := E.property.ι ⋙ Center.forget C
  let P := subquotientImage F
  have t := subquotientImage.isTensorSubcategory k F
  have base : P ρ.rep := ⟨⟨X,hx⟩,ρ.rep,f,𝟙 _,inferInstanceAs (Mono f),inferInstance⟩
  intro V
  have all : tensorSerreClosure (fun Y => Y = ρ.rep) V := by
    rw [show tensorSerreClosure (fun Y => Y = ρ.rep) = ⊤ from h.generator]
    trivial
  exact all P t (t.serre k) (by rintro _ rfl; exact base)

variable {X Y : Center C} (f : ρ.rep ⟶ X.1) [Mono f] (g : ρ.rep ⟶ Y.1) [Mono g]
include f g

/-- Commuting central objects over the exceptional simple give two
dominant restrictions, and hence a braiding on C. -/
theorem braiding_of_centralizes (cen : Centralizes X Y) :
    Nonempty (BraidedCategory C) := by
  let := SimpleClass.fintype k (Center C)
  let E := centralizerClasses k (fun Z => Z = Y)
  have hx : E.property X := by
    unfold E
    rw [centralizerClasses_property]
    rintro _ rfl
    exact cen
  have hy : E.centralizer.property Y := by
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property]
    intro Z hz
    change (centralizerClasses k (fun Z => Z = Y)).property Z at hz
    rw [centralizerClasses_property] at hz
    exact (hz Y rfl).symm
  exact ⟨(section_of_dominant_pair E (h.dominant_of_exceptional E hx f)
    (h.dominant_of_exceptional _ hy g)).braiding⟩

variable [Simple X] [Simple Y]
    (pos : 0 < fusionMultiplicity k ρ.rep ρ.rep ρ.rep)
include pos

/-- For positive exceptional coefficient, scalar monodromy suffices. -/
theorem braiding_of_scalar (cen : HasScalarDoubleBraiding k X Y) :
    Nonempty (BraidedCategory C) := by
  have sd : fusionDualClass k ρ = ρ := h.basedRing.selfDual
  have e : ρ.rep ≅ (ρ.repᘁ : C) := eqToIso (congrArg SimpleClass.rep sd.symm) ≪≫
    @SimpleClass.repOfIso _ _ _ (ρ.repᘁ : C) (simple_rightDual k ρ.rep)
  have a : 0 < Module.finrank k (ρ.rep ⟶ (Y.1ᘁ : C)) := by
    rw [(Linear.homCongr k e (Iso.refl _)).finrank_eq,rightDual_hom_finrank]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨g,fun z => id_nonzero ρ.rep
      ((cancel_mono g).mp (by rw [Category.id_comp,zero_comp,z]))⟩
  obtain ⟨q,nq⟩ := Module.finrank_pos_iff_exists_ne_zero.mp a
  obtain ⟨p,np⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let := mono_of_nonzero_from_simple nq
  let := mono_of_nonzero_from_simple np
  let := MultiringCategory.mono_tensorHom k g q
  have t := (hasScalarDoubleBraiding_iff_centralizes_tensor_dual X Y).mp cen
  exact h.braiding_of_centralizes (Y:=Y ⊗ (Yᘁ : Center C)) f (p ≫ (g ⊗ₘ q)) t

theorem braiding_of_simple_product [Simple (X ⊗ Y)] : Nonempty (BraidedCategory C) := by
  obtain ⟨c,e⟩ := endomorphism_simple_eq_smul_id k (doubleBraiding X Y).hom
  have nz : c ≠ 0 := by
    intro z
    rw [z,zero_smul] at e
    exact id_nonzero (X ⊗ Y) (by rw [← (doubleBraiding X Y).hom_inv_id,← e,zero_comp])
  exact h.braiding_of_scalar f g pos ⟨Units.mk0 c nz,e.symm⟩

end CatLib.IsNearIntegralAt
