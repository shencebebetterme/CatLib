/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:16:42 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.ScalarExtension
public import CatLib.FusionCategory.SuperWitt.MinimalExtension
public import CatLib.FusionCategory.SuperWitt.DimensionTwo

/-! # Characteristic subcategories of a self-reverse representative -/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Stable
variable (X : Witt.Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
local notation "R" => P ⊓ centralizer (P)
variable {S T : ClosedSimpleClasses ℂ X.C}

variable (e : LinearBraidedEquivalence ℂ X.C X.reverse.C)
abbrev pull : (Sub) ≃o (Sub) := comapEquivalence ℂ e.equiv
local notation "p" => pull X e

omit [Fintype (SimpleClass X.C)] in
theorem pull_centralizer (S : Sub) : p S.centralizer = (p S).centralizer := by
  let T : ClosedSimpleClasses ℂ X.reverse.C := S
  have eq : T.centralizer = S.centralizer := by
    apply SetLike.ext
    intro i
    change braidedCentralizer T.property i.rep ↔ braidedCentralizer S.property i.rep
    exact forall_congr' fun V => imp_congr_right fun _ => centralizes_reverse_iff (C:=X.C) i.rep V
  have h := comap_centralizer e T
  rw [eq] at h
  exact h

omit [Fintype (SimpleClass X.C)] in
theorem pull_radical : p (R) = (R) := by
  have h : p (P) = P := comap_pointed e
  rw [map_inf,pull_centralizer,h]

def restricted (h : p S = S) :
    letI := BraidedFusionCategory.ofExisting ℂ S.Category
    @LinearBraidedEquivalence ℂ _ S.Category S.Category _ _ _ _ _ (reverseBraiding S.Category)
      _ _ _ _ := by
  let : Fintype (SimpleClass X.reverse.C) := inferInstanceAs (Fintype (SimpleClass X.C))
  let T : ClosedSimpleClasses ℂ X.reverse.C := S
  have h' : comapEquivalence ℂ e.equiv T = S := h
  have b := restrict_equiv e T
  rw [h'] at b
  exact b

theorem of_fermion (an : IsCompletelyAnisotropic ℂ X.C)
    (j : LinearBraidedEmbedding ℂ (SVec ℂ) X.C)
    (h : FusionImage.classes ℂ j.F j.ff = R)
    (r : LinearBraidedEquivalence ℂ X.C X.reverse.C) :
    baseChange ℂ (Witt.classOf X) ∈ pointedImage ⊔ orderTwo := by
  let S := Complement.sub j
  have f : pull X r S = S := by
    dsimp only [S,Complement.sub]
    rw [h,pull_centralizer,pull_radical]
  let := BraidedFusionCategory.ofExisting ℂ S.Category
  have a := anisotropic_of_embedding (C:=S.Category)
    {F:=S.property.ι,ff:=S.property.fullyFaithfulι} an
  rw [baseChange_eq_complement (U:=X) j]
  exact self_reverse_class (Complement.model j X.nd) a (restricted X r f)

theorem of_nondegenerate (an : IsCompletelyAnisotropic ℂ X.C)
    (nd : IsMugerNondegenerate (P).Category)
    (r : LinearBraidedEquivalence ℂ X.C X.reverse.C) :
    baseChange ℂ (Witt.classOf X) ∈ pointedImage ⊔ orderTwo := by
  let S := (P).centralizer
  have f : pull X r S = S := by
    dsimp only [S]
    rw [pull_centralizer,show pull X r (P) = P from comap_pointed r]
  let := BraidedFusionCategory.ofExisting ℂ S.Category
  let := BraidedFusionCategory.ofExisting ℂ (P).Category
  let U := Witt.ofCategory ℂ (P).Category nd
  let V := Witt.ofCategory ℂ S.Category (((P).nondegenerate_centralizer_iff nd).mpr X.nd)
  have a := anisotropic_of_embedding (C:=S.Category)
    {F:=S.property.ι,ff:=S.property.fullyFaithfulι} an
  have no (W : S.Category) (w : IsTensorInvertible W) : Nonempty (W ≅ 𝟙_ S.Category) := by
    let : Simple (𝟙_ S.Category) := FusionCategory.simpleUnit ℂ
    let : Simple W := w.simple
    let : Simple W.obj := S.simple_underlying W
    let i := SimpleClass.of W.obj
    have m : (P).mem i := (w.map S.property.ι).of_iso (SimpleClass.repOfIso W.obj).symm
    have b : S.mem i := (S.simple_rep i).mp
      (S.property.prop_of_iso (SimpleClass.repOfIso W.obj).symm W.property)
    have eq := eq_unit_of_mem_centralizer nd i m b
    have iso := (SimpleClass.repOfIso W.obj).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq) ≪≫
      fusionUnitClassRepIso ℂ
    exact ⟨S.property.isoMk iso⟩
  let d : Witt.Product U V X :=
    { F := (P).property.ι
      G := S.property.ι
      ff := (P).property.fullyFaithfulι
      gg := S.property.fullyFaithfulι
      centralizer := fun W => by
        constructor
        · rintro ⟨B,⟨u⟩⟩ A
          have m : S.property W := S.property.prop_of_iso u B.property
          rw [show S = (P).centralizer from rfl,centralizer,centralizerClasses_property] at m
          exact (m _ A.property).symm
        · intro h
          have m : S.property W := by
            rw [show S = (P).centralizer from rfl,centralizer,centralizerClasses_property]
            exact fun Z hz => (h ⟨Z,hz⟩).symm
          exact ⟨⟨W,m⟩,⟨Iso.refl _⟩⟩ }
  rw [← d.add,map_add]
  have m : baseChange ℂ (Witt.classOf U) ∈ pointedImage :=
    ⟨_,AddSubgroup.subset_closure ⟨U,invertibles_pointed ℂ X.C,rfl⟩,rfl⟩
  exact (pointedImage ⊔ orderTwo).add_mem ((show pointedImage ≤ pointedImage ⊔ orderTwo from le_sup_left) m)
    (trivial_pointed_part V a no (restricted X r f))

end Stable
end CatLib.SuperWitt
