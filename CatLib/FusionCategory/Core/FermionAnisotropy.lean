/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:36:01 +08:00
-/
module

public import CatLib.FusionCategory.Core.FermionProjection

/-! # Weak anisotropy descends to a nondegenerate complement of the fermion -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory subBraided
open FusionCenter PointedBraiding
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Inv" => invertibles k C
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

open AbelianThreeCocycle
variable {S : ClosedSimpleClasses k C} {f : SimpleClass C} (h : FermionComplement S f)
include h

set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

/-- Project an ambient orbit to the complement. Orthogonal invariance of
a Tannakian subgroup supplies a nonidentity label whose entire orbit stays
in the subgroup, even if some symmetries move the complement. -/
theorem FermionComplement.weaklyAnisotropic (ns : IsMugerNondegenerate S.Category)
    (wi : IsWeaklyIntegralFusion (C := C) k) (w : WeaklyAnisotropic k C) :
    WeaklyAnisotropic k S.Category := by
  let := FusionCategory.simpleUnit (C := C) k
  let := SimpleClass.fintype k S.Category
  have pt := S.pointed_iff_le_invertibles.mpr h.le
  let := PointedFusionCategory.ofExisting k S.Category pt
  obtain ⟨G,gp,fin,v,⟨E⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence k S.Category
  let := Fintype.ofFinite G
  let := GradedVec.twistedBraiding v.property
  let q := diagonal G kˣ v
  let X (x : G) : S.Category := E.equiv.functor.obj (GradedVec.line k x)
  let M : Marking q.val X := ⟨v,fun _ => rfl,E,fun _ => ⟨Iso.refl _⟩⟩
  let Y (x : G) : C := (X x).obj
  have inv (x) : IsTensorInvertible (Y x) := (pt _ (M.simple x)).map S.property.ι
  have cover (i) (hi : S.mem i) : ∃ x, Nonempty (Y x ≅ i.rep) := by
    obtain ⟨j,r⟩ := S.simpleEquiv.surjective ⟨i,hi⟩
    obtain ⟨x,⟨e⟩⟩ := M.cover j.rep inferInstance
    refine ⟨x,⟨S.property.ι.mapIso e ≪≫ (S.underlyingRepIso j).symm ≪≫ ?_⟩⟩
    exact eqToIso (congrArg (fun a => a.val.rep) r)
  have self (x) : (β_ (Y x) (Y x)).hom = (q.val x : k) • 𝟙 _ :=
    self_map S.property.ι (M.self x)
  have proj := h.project q Y inv cover self (fun x y => double_map S.property.ι (M.double x y))
  intro T ch tan
  let U := S.inside T
  have t : U.Tannakian := S.inside_tannakian T tan
  let P x := T.property (X x)
  have even (x) (p : P x) : q.val x = 1 := by
    let := ((inv x).tensor (inv x)).simple
    have id := t.self_one wi (Y x) (inv x) ((S.inside_iff T _).mpr p)
    exact Units.ext (smul_left_injective k (id_nonzero _) ((self x).symm.trans id))
  have isotropic (x y) (p : P x) (r : P y) : bilinear q x y = 1 := by
    let := ((inv x).tensor (inv y)).simple
    have m := (property_le_iff ..).mpr t.1 (Y x) ((S.inside_iff T _).mpr p)
    rw [centralizer,centralizerClasses_property] at m
    have id : (β_ (Y x) (Y y)).hom ≫ (β_ (Y y) (Y x)).hom = 𝟙 _ :=
      m _ ((S.inside_iff T _).mpr r)
    exact Units.ext (smul_left_injective k (id_nonzero (Y x ⊗ Y y))
      ((double_map S.property.ι (M.double x y)).symm.trans (id.trans (one_smul k _).symm)))
  have orth (e : PointedPicard.orthogonal q.val) (x) (p : P x) : P (e.val x) := by
    obtain ⟨l,rfl⟩ := M.onLabels_surjective e
    exact T.property.prop_of_iso (M.onLabels_iso l x).some ((ch.mem l _).mpr p)
  have square (x) (p : P x) : P (x*x) :=
    T.isTensor.of_iso (M.tensorIso x x) (T.isTensor.tensor p p)
  apply le_antisymm _ bot_le
  rw [bottom_eq_trivial]
  intro i hi
  obtain ⟨a,⟨e⟩⟩ := M.cover i.rep inferInstance
  have pa : P a := T.property.prop_of_iso e.symm ((T.simple_rep i).mpr hi)
  by_cases u : a = 1
  · subst a
    change i = fusionUnitClass k
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr
      ⟨e.symm ≪≫ M.oneIso ≪≫ (fusionUnitClassRepIso k).symm⟩
  obtain ⟨x,ne,fix⟩ := PointedPicard.isotropic_orbit q (M.injective ns) P orth
    isotropic even square a pa u
  have px := (fix id (fun _ _ => rfl)).1
  let := (inv x).simple
  have orbit (l : LinearBraidedEquivalence k C C) : U.property (l.equiv.functor.obj (Y x)) := by
    obtain ⟨g,b,j⟩ := proj l
    obtain ⟨p,r⟩ := fix g b
    obtain ⟨d⟩ := j x (r.trans (even x px).symm)
    exact U.property.prop_of_iso d.symm ((S.inside_iff T _).mpr p)
  obtain ⟨d⟩ := w.orbit t orbit
  exact (ne (M.unique ((S.property.isoMk d : X x ≅ 𝟙_ S.Category) ≪≫ M.oneIso.symm))).elim

end CatLib.ClosedSimpleClasses
