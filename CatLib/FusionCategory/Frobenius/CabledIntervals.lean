/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:23:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedWords

/-! # Removing the internal twists from a rotation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open Association Disk Sphere ColoredBraid Limits
attribute [local instance] Abelian.hasFiniteBiproducts finite_end

variable {I : Type*} [Fintype I] {F : I → C} {L : Layout F X} {K : Layout F Y}
    {n r i j a b c d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GroupOf r n) V} {f : FreePair} {s : System C κ}
    {g h : GroupOf r n} {t : BraidingTwist C}

open Disk.Intervals

theorem back_interval (m : ℕ) (h : i+d ≤ n) :
    back m n (twist (strand n) i d) = twist (strand (m+n)) i d := by
  let H := strand_artin n
  rw [← (placed H i d h).twist_map]
  suffices Places (strand (m+n)) i ((back m n).comp (place H i d h)) from this.twist_map
  intro k
  rw [MonoidHom.comp_apply,placed H i d h,strand,dite_eq_left (by omega),back_generator,
    strand,dite_eq_left (by omega)]
  rfl

theorem back_acts (L : Layout F X) {l : Y ⟶ Y} (h : K.Acts i d l) :
    (L.join K).Acts i d (X ◁ l) := by
  have stable : K.colors ∘ endpointPerm _ (twist (strand K.size) i d) = K.colors := by
    rw [show endpointPerm _ (twist _ _ _) = 1 from (interval_twist _ _ _ h.1).pure]; rfl
  refine ⟨show i+d ≤ L.size+K.size from by have := h.1; omega,?_⟩
  simp only [Layout.join]
  rw [← back_interval _ h.1,Category.assoc,back_action F _ _ stable,← Category.assoc,
    tensorHom_comp_whiskerLeft,h.2,whiskerLeft_comp_tensorHom_assoc]

/-- The double crossing of two packets with the packet twists removed. -/
def crossing (T : Association.Intervals (GroupOf r n) n) (a b c : ℕ) :=
  (T.t a b * T.t b c)⁻¹ * T.t a c

theorem drop_twists (T : Association.Intervals (GroupOf r n) n)
    (w : PentagonWord f) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (dn : d ≤ n) :
    evaluate (crossing T a b c) (crossing T b c d) f = Association.rotation T f a b c d := by
  have i := T.nested le_rfl ab bc (cd.trans dn)
  have j := T.nested ab bc le_rfl (cd.trans dn)
  have k := T.nested le_rfl bc cd dn
  have l := T.nested bc cd le_rfl dn
  have x := T.apart ab le_rfl (bc.trans cd) dn
  have y := T.apart (ab.trans bc) le_rfl cd dn
  have u := (i.mul_right j).inv_right
  have v := (k.mul_right l).inv_right
  have h : Commute (T.t a b * T.t b c) (T.t b c * T.t c d) :=
    ((T.apart ab le_rfl bc (cd.trans dn)).mul_right (T.apart ab bc cd dn)).mul_left
      ((Commute.refl _).mul_right (T.apart bc le_rfl cd dn))
  rw [crossing,crossing,← u.eq,← v.eq]
  exact w.drop u.symm (x.mul_left k.symm).inv_left
    (j.symm.mul_left y.symm).inv_left v.symm h.inv_left.inv_right
end Cable


end CatLib.Frobenius.Growth
