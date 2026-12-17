/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:12:12 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Transfer
public import CatLib.FusionCategory.ModularHeight.Row
public import CatLib.FusionCategory.Sphericalization.PivotalHeight

/-! # The modular criterion for a dominant central functor

A braided fully faithful lift to the center allows a pivot on the
target to be tested using the algebra obtained from the right adjoint.
The slope order is exactly the order of the square of the corresponding
invertible object.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalDescent
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut ModularHeight
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] (F : C ⥤ Center D) (U : D ⥤ C)
    (adj : (F ⋙ Center.forget D) ⊣ U) (t : BraidingTwist C)

include adj in
theorem fixesUnit_iff :
    FixesUnit F t ↔ t.θ.hom.app (U.obj (𝟙_ D)) = 𝟙 _ := by
  let A := U.obj (𝟙_ D)
  have h (X : C) (f : (F.obj X).1 ⟶ 𝟙_ D) :
      adj.homEquiv X _ ((F.map (t.θ.hom.app X)).f ≫ f) =
      adj.homEquiv X _ f ≫ t.θ.hom.app A :=
    (adj.homEquiv_naturality_left (t.θ.hom.app X) f).trans
      (t.θ.hom.naturality (adj.homEquiv X _ f)).symm
  constructor
  · intro hf
    obtain ⟨f, he⟩ := (adj.homEquiv A (𝟙_ D)).surjective (𝟙 A)
    have e := h A f
    rw [hf A f, he, Category.id_comp] at e
    exact e.symm
  · intro ht X f
    apply (adj.homEquiv X _).injective
    erw [h, ht, Category.comp_id]

end

section
variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [FusionCategory ℂ D] (F : C ⥤ Center D) [F.Braided] [F.Additive] [F.Linear ℂ]
    [F.Full] [F.Faithful] (dom : ∀ A, ∃ X, Nonempty (Retract A (F.obj X).1))
    (r : RibbonStructure C) (nd : IsMugerNondegenerate C)

/-- Modify the balancing by a tensor automorphism. -/
def twistBy (s : TensorIdentityAut C) : BraidingTwist C where
  θ := s.val.asIso ≪≫ r.θ
  tensor X Y := by
    change s.app (X ⊗ Y) ≫ r.θ.hom.app _ = (doubleBraiding X Y).hom ≫
      ((s.app X ≫ r.θ.hom.app X) ⊗ₘ (s.app Y ≫ r.θ.hom.app Y))
    rw [r.tensor, ← Category.assoc, ← s.naturality, app_tensor,
      Category.assoc, tensorHom_comp_tensorHom]

/-- Every balancing is a unique modification of a chosen ribbon twist. -/
theorem exists_twistBy (t : BraidingTwist C) : ∃ s, twistBy r s = t := by
  let b := r.toBraidingTwist.toPivotal
  let s := b.ratio t.toPivotal
  refine ⟨s, ?_⟩
  have e : (twistBy r s).θ = t.θ := by
    apply Iso.ext
    ext X
    change ((t.θ.hom.app X ≫ (drinfeldIso X).hom) ≫
      (drinfeldIso X).inv ≫ r.θ.inv.app X) ≫ r.θ.hom.app X = _
    simp only [Category.assoc, r.θ.inv_hom_id_app, Category.comp_id, Iso.hom_inv_id_assoc]
  exact (show ∀ a b : BraidingTwist C, a.θ = b.θ → a = b by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ h; cases h; rfl) _ _ e

theorem twistBy_slope (s : TensorIdentityAut C) :
    pivotalSlopeAut ℂ (twistBy r s).toPivotal = (s ^ 2)⁻¹ := by
  have e : (twistBy r s).toPivotal = r.toBraidingTwist.toPivotal.modify s := by
    apply (show ∀ {a b : PivotalStructure C}, a.iso = b.iso → a = b by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ h; cases h; rfl)
    apply Iso.ext
    ext X
    exact Category.assoc _ _ _
  rw [e, pivotalSlopeAut_modify _ r.isSpherical]

include dom nd in
theorem order_eq (g : (Skeleton C)ˣ) (p : PivotalStructure D)
    (hp : Induces F (twistBy r (monodromyHom C g)) p) :
    slopeOrder p = orderOf (g ^ 2) := by
  have e (m : ℕ) : slopeOrder p ∣ m ↔ orderOf (g ^ 2) ∣ m := by
    rw [slopeOrder_dvd_iff, slope_pow_iff F _ p hp dom, twistBy_slope,
      inv_pow, inv_eq_one, ← map_pow, ← map_pow, orderOf_dvd_iff_pow_eq_one]
    exact (map_eq_one_iff _ (monodromyHom_injective ℂ nd))
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

variable (U : D ⥤ C) (adj : (F ⋙ Center.forget D) ⊣ U)
    [MonObj (U.obj (𝟙_ D))] (h : IsConnectedEtaleAlgebraObject ℂ (U.obj (𝟙_ D)))
    [Fintype (SimpleClass C)]

include adj h nd dom in
/-- The entire set of slope orders is determined by the invertible rows. -/
theorem slopeOrders :
    Set.range (slopeOrder (C := D)) =
      {m | ∃ g : (Skeleton C)ˣ, rowSum ℂ r (U.obj (𝟙_ D)) g ≠ 0 ∧ orderOf (g ^ 2) = m} := by
  ext m
  constructor
  · rintro ⟨p, rfl⟩
    let t := (centerBraidingTwist p).pullback F
    obtain ⟨s, es⟩ := exists_twistBy r t
    obtain ⟨g, rfl⟩ := monodromyHom_surjective ℂ nd s
    have hp : Induces F (twistBy r (monodromyHom C g)) p := es.symm ▸ induces_pullback F p
    refine ⟨g, (rowSum_ne_zero_iff ℂ r h g).mpr ?_, (order_eq F dom r nd g p hp).symm⟩
    exact (fixesUnit_iff F U adj _).mp (fixesUnit_of_induces F _ p hp)
  · rintro ⟨g, hg, rfl⟩
    let t := twistBy r (monodromyHom C g)
    have ht : FixesUnit F t :=
      (fixesUnit_iff F U adj t).mpr ((rowSum_ne_zero_iff ℂ r h g).mp hg)
    obtain ⟨p, hp⟩ := (exists_induced_iff F t dom).mpr ht
    exact ⟨p, order_eq F dom r nd g p hp⟩

end
end CatLib.PivotalDescent
