/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:50:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointedTransport
public import CatLib.FusionCategory.Frobenius.BraidFunctor
public import CatLib.FusionCategory.Frobenius.BraidRetract
public import CatLib.FusionCategory.Center.LagrangianTransport

/-! # Braid splitting for group-theoretical categories

After passage to a pointed center, tensor products of transported simple
summands give a finite family preserved by every elementary crossing.
This avoids any choice of unitary structure or bound on the braid image.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits FusionCenter ArtinBraid BraidPadding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {P C : Type*} [Category.{0} P] [FusionCategory ℂ P]
    [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]

namespace Frame
variable (pt : IsPointedTensorCategory (C := P)) (X : Center P) (F : Frame X.1)

def powers : (n : ℕ) → Frame (word X n).1
  | 0 => unit
  | n+1 => (powers n).tensor pt F

theorem crosses (braid : (F.tensor pt F).Carries (F.tensor pt F) (X.2.β X.1).hom)
    (n i : ℕ) (hi : i + 1 < n) :
    (powers pt X F n).Carries (powers pt X F n) (crossing X (𝟙_ (Center P)) n i).hom.f := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        let L := powers pt X F n
        have h := Carries.tensor pt L.identity braid
        rw [id_tensorHom] at h
        have u : (L.tensor pt (F.tensor pt F)).Carries ((L.tensor pt F).tensor pt F)
            (α_ (word X n) X X).inv.f := by
          rw [Center.associator_inv_f]
          exact unassociate pt L F F
        exact (associate pt L F F).comp (h.comp u)
    | succ i =>
      have h := Carries.tensor pt (ih i (by omega)) F.identity
      rw [tensorHom_id] at h
      exact h

def underlying (n : ℕ) : GroupOn n →* Aut (word X n).1 :=
  ((Center.forget P).mapAut _).comp (action X (𝟙_ (Center P)) n)

include pt in
theorem center_split (n : ℕ) (A : P) :
    (post (underlying X n) A).IsSemisimpleRepresentation := by
  obtain ⟨L,hL⟩ := braided_frame pt X.2
  apply split _ (powers pt X L n) (Set.range (generator n))
  · rw [generator,PresentedGroup.closure_range_of]
  · rintro _ ⟨i,rfl⟩
    change Carries _ _ (action X (𝟙_ (Center P)) n (generator n i)).asIso.hom.f
    rw [action_generator]
    exact crosses pt X L hL n i (by omega)

end Frame

namespace Slots

/-- A faithful linear braided functor into a pointed center suffices, even
when the image is not closed under taking summands. -/
theorem splitting_of_pointed_center (pt : IsPointedTensorCategory (C := P))
    (J : C ⥤ Center P) [J.Braided] [J.Additive] [J.Linear ℂ] [J.Faithful] :
    BraidSplitting C := by
  intro X S _ n
  let e := DiskMap.mapPowerIso J X n
  let R := Center.forget P
  let f : (S ⟶ word X n) →ₗ[ℂ] ((J.obj S).1 ⟶ (word (J.obj X) n).1) :=
    (R.mapLinearMap ℂ).comp ((Linear.rightComp ℂ _ e.inv).comp (J.mapLinearMap ℂ))
  refine by_embedding _ _ f ?_ ?_ (Frame.center_split pt (J.obj X) n (J.obj S).1)
  · intro a b h
    apply J.map_injective
    apply (cancel_mono e.inv).mp
    exact R.map_injective h
  · intro g a
    have eq : e.hom ≫ J.map (move X g) = move (J.obj X) g ≫ e.hom :=
      DiskMap.move_square J X g
    have sq : J.map (move X g) ≫ e.inv = e.inv ≫ move (J.obj X) g := by
      rw [← cancel_epi e.hom,← Category.assoc,eq,Category.assoc,e.hom_inv_id,
        Category.comp_id,e.hom_inv_id_assoc]
    change R.map (J.map (a ≫ move X g) ≫ e.inv) =
      R.map (J.map a ≫ e.inv) ≫ R.map (move (J.obj X) g)
    rw [← R.map_comp,J.map_comp,Category.assoc,sq,Category.assoc]

/-- All ordinary braid multiplicities of a braided group-theoretical fusion
category are completely reducible. -/
theorem group_theoretical_braid_splitting (gt : IsGroupTheoreticalFusion ℂ C) :
    BraidSplitting C := by
  obtain ⟨D,pt,centers⟩ := gt
  obtain ⟨E⟩ := centers.nonempty_linearBraidedEquivalence
  let : (Center.ofBraided C).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided C).Linear ℂ := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided C).Faithful := centerOfBraidedFullyFaithful.faithful
  exact splitting_of_pointed_center pt (Center.ofBraided C ⋙ E.equiv.functor)

theorem group_theoretical_pure_splitting (gt : IsGroupTheoreticalFusion ℂ C) :
    PureSplitting C :=
  braid_iff_pure.mp (group_theoretical_braid_splitting gt)

end Slots
end CatLib.Frobenius.Disk
