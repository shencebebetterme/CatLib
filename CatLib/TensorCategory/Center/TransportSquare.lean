/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:32:09 +08:00
-/
module

public import CatLib.TensorCategory.Center.ComparisonIsomorphism

/-! # Transporting a positive Morita comparison along the opposite stabilizer -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
open MonoidalOpposite Limits MonoidallyIsomorphic DualModuleCategory PositiveAction
universe u v
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C] (M : PicardModule k C)
local notation "N" => reverseBraided (A := C)
local notation "P" => Center.ofBraided C
local notation "O" => CenterOpposite.functor C
local notation "U" => Center.forget Cᴹᵒᵖ
local notation "R" => M.morita.dual.equiv.functor
local notation "I" => positiveInduction k C M.carrier
local notation "J" => centerAction C M.carrier k
local notation "DC" => DualModuleCategory C M.carrier k
local notation "V" => Center.forget (DC)
local notation "L" => (J) ⋙ V
local notation "B" => (O) ⋙ U ⋙ R
local notation "H" => M.morita.transport.equiv.functor

theorem lift_positive (X : C) (Z : Center C) (p : Z ≅ (P).obj X)
    (u : X ≅ Z.1) : ∃ r : (P).obj X ≅ Z, r.hom.f = u.hom := by
  refine ⟨(P).mapIso (u ≪≫ (Center.forget C).mapIso p) ≪≫ p.symm,?_⟩
  change (u.hom ≫ p.hom.f) ≫ p.inv.f = _
  rw [Category.assoc,← Center.comp_f,Iso.hom_inv_id,Center.id_f,Category.comp_id]

theorem square : MonoidallyIsomorphic (𝟭 (Center C) ⋙ L) ((H) ⋙ B) := by
  have a : MonoidallyIsomorphic (L) ((H) ⋙ B) :=
    (M.morita.dual.selected_comparison.whiskerRight _).trans <| (assoc _ _ _).trans <|
      ((induction_forget (R)).whiskerLeft _).trans (assoc _ _ _)
  exact MonoidallyIsomorphic.trans
    ⟨(L).leftUnitor,inferInstanceAs (NatTrans.IsMonoidal (L).leftUnitor.hom)⟩ a

theorem agreement (i : 𝟭 (Center C) ⋙ L ≅ (H) ⋙ B) (X : C) :
    ∃ r : (P).obj X ≅ (H).obj ((P).obj X), ∀ m : M.carrier,
      (component M i ((P).obj X) m).hom = r.hom.f ⊵ₗ m := by
  obtain ⟨p,_⟩ := (BraidedAutEquivClass.mem_trivialOn _ _ _).mp M.positive
  let := M.positiveTest
  let z := (H).obj ((P).obj X)
  let e : (I).obj X ≅ (I).obj z.1 := i.app ((P).obj X)
  let u := (I).preimageIso e
  obtain ⟨r,t⟩ := lift_positive X z (p.app X) u
  refine ⟨r,fun m => ?_⟩
  rw [t]
  have w : (I).map u.hom = e.hom := (I).map_preimage _
  exact congrArg (fun f => ev M f m) w.symm


theorem transported (K : Center C ⥤ Center C) [K.Braided]
    (p : MonoidallyIsomorphic ((N) ⋙ K) (N)) :
    MonoidallyIsomorphic (((H) ⋙ K) ⋙ B) ((K ⋙ H) ⋙ B) := by
  obtain ⟨e,t⟩ := p
  obtain ⟨i,h⟩ := square M
  let a := ofIso M i h
  have c := a.compatible (agreement M i)
  have s := a.transport (e := e) (fun m n => ModuleInternalHom.exists_rep (C := C) k m n) c
  have j := (comparison_iff M).mpr s
  have l : MonoidallyIsomorphic (𝟭 (Center C) ⋙ K) K :=
    ⟨K.leftUnitor,inferInstanceAs (NatTrans.IsMonoidal K.leftUnitor.hom)⟩
  have u : MonoidallyIsomorphic (𝟭 (Center C) ⋙ L) (L) :=
    ⟨(L).leftUnitor,inferInstanceAs (NatTrans.IsMonoidal (L).leftUnitor.hom)⟩
  exact j.symm.trans <| (l.whiskerRight (L)).trans <|
    ((u.symm.trans (square M)).whiskerLeft K).trans (assoc _ _ _).symm


theorem reflect (F G : Center C ⥤ Center C) [F.Braided] [G.Braided]
    [F.IsEquivalence] (p : MonoidallyIsomorphic (F ⋙ B) (G ⋙ B)) :
    MonoidallyIsomorphic F G := by
  have q : MonoidallyIsomorphic ((F ⋙ O) ⋙ U) ((G ⋙ O) ⋙ U) :=
    MonoidallyIsomorphic.cancel (R) <|
      (assoc _ _ _).trans <| (assoc _ _ _).trans <| p.trans <|
      (assoc _ _ _).symm.trans (assoc _ _ _).symm
  let a := reverseBoth F
  let b := reverseBoth G
  let c := CenterOpposite.braided (C := C)
  let := reverseBraiding (Center C)
  let : F.Braided := a
  let : G.Braided := b
  let : (O).Braided := c
  apply MonoidallyIsomorphic.cancel (O)
  apply monoidallyIsomorphic_of_forget (F ⋙ O) (G ⋙ O) _ q
  intro Y
  let s := (P).obj Y.unmop
  let z := (O ⋙ U).mapIso (F.objObjPreimageIso s)
  exact ⟨F.objPreimage s,z.hom,inferInstanceAs (IsSplitEpi z.hom)⟩

open BraidedAutEquivClass

theorem commute (K : LinearBraidedEquivalence k (Center C) (Center C))
    (p : of K ∈ trivialOn k (N)) : Commute (of K) (of M.morita.transport) := by
  change of K * of M.morita.transport = of M.morita.transport * of K
  rw [of_mul,of_mul,of_eq_iff]
  exact reflect M ((H) ⋙ K.equiv.functor) (K.equiv.functor ⋙ H)
    (transported M _ ((mem_trivialOn _ _ _).mp p))

end CatLib.SectionTransport
