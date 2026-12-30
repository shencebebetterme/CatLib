/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:50:24 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.CentralLift
public import CatLib.Modular.PositiveInvertible
public import CatLib.Modular.OrderTwoRows
public import CatLib.TensorCategory.Ribbon.Vafa.Channels
public import CatLib.FusionCategory.Grading.CentralPointed

/-! # The central sign has trivial self-crossing

The restriction of the codegree-three constituent contains the sign once.
Its translate by the lifted sign therefore still occurs in the induced unit.
Balancing on this pair determines the sign twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Row
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

local notation "T" => table Model.izumiEquivariantization
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = T)
    [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
local notation "L" => SimpleClass (Center C)
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "S" => centerNormalizedS p (R)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "r" => restriction e

theorem diagonal : (T).DiagonalSupport := by unfold FusionTable.DiagonalSupport; decide

omit [Fintype (SimpleClass (Center C))] [IsFusionCategory ℂ (Center C)] in
include h in
theorem central_square {z : L} (s : (r z).IsSign) :
    Nonempty (z.rep ⊗ z.rep ≅ 𝟙_ (Center C)) := by
  obtain ⟨f⟩ := sign_iso s
  obtain ⟨q⟩ := sign_square h
  exact diagonal.unit_lift h _ ((f ⊗ᵢ f) ≪≫ q)

include h hs hp in
private theorem trace_label :
    ∃ t : L, r t 1 = 1 ∧ twistScalar ℂ (R) t = 1 ∧
      ∀ z : L, (r z).IsSign → (R).sMatrix ℂ t z = ribbonSimpleDimension (R) t := by
  obtain ⟨_,_,t,v,m,b⟩ := induced_rows h p hs hp
  have a := (@size_coordinates (r t) 4 (by rw [m,mass]; push_cast; ring)).1
  have c := cross_bound h t
  rw [v,one_mul] at c
  unfold light at a
  have vt := (vacuum_restriction h t).symm.trans v
  have tw := Restriction.twist_fixed p (R) (centerBraidingTwist_induced p) t
  refine ⟨t,by omega,by simpa [vt] using tw,fun z s => ?_⟩
  have x : (R).sMatrix ℂ t z / (D) = 1 / 3 := b z s
  rw [div_eq_iff (sphericalGlobalDimension_ne_zero p hs),pivotal_mass h p hp] at x
  rw [x,simple_size h p hs hp,m]
  push_cast
  ring

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] [IsFusionCategory ℂ (Center C)] in
private theorem unit_in_product {z t : L} (sq : (e 1).rep ⊗ (e 1).rep ≅ 𝟙_ C)
    (s : z.rep.1 ≅ (e 1).rep) (occ : r t 1 = 1) :
    ∃ f : 𝟙_ C ⟶ (z.rep ⊗ t.rep : Center C).1, f ≠ 0 := by
  let J := (e 1).rep
  let : (tensorLeft J).IsEquivalence := (tensorLeftEquivalenceOfInverse sq sq).isEquivalence_functor
  obtain ⟨f,n⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (J ⟶ t.rep.1) from Nat.zero_lt_one.trans_eq occ.symm)
  refine ⟨sq.inv ≫ (J ◁ f) ≫ (s.inv ▷ t.rep.1),?_⟩
  intro eq
  have nz : J ◁ f = 0 := by
    apply (cancel_mono (s.inv ▷ t.rep.1)).mp
    apply (cancel_epi sq.inv).mp
    rw [eq,Limits.zero_comp,Limits.comp_zero]
  apply n
  apply (tensorLeft J).map_injective
  rw [Functor.map_zero]
  exact nz

include hs in
private theorem untwisted {W : Center C} [Simple W] {f : 𝟙_ C ⟶ W.1} (ne : f ≠ 0) :
    (R).θ.hom.app W = 𝟙 W := by
  let j := SimpleClass.of W
  let q : j.rep.1 ≅ W.1 := (Center.forget C).mapIso (SimpleClass.repOfIso W)
  have v : Restriction.vacuum j ≠ 0 := by
    rw [Restriction.vacuum_eq,(Linear.homCongr ℂ (Iso.refl _) q).finrank_eq]
    exact (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,ne⟩).ne'
  have tw := Restriction.twist_fixed p (R) (centerBraidingTwist_induced p) j
  have one : twistScalar ℂ (R) j = 1 :=
    mul_right_cancel₀ (show (Restriction.vacuum j : ℂ) ≠ 0 by exact_mod_cast v)
      (tw.trans (one_mul _).symm)
  have eq : twistScalar ℂ (R) j • 𝟙 W = (R).θ.hom.app W := Vafa.twist_of_simple ℂ (R) W
  rw [← eq,one,one_smul]

include h hs hp in
theorem central_twist {z : L} (s : (r z).IsSign) :
    twistScalar ℂ (R) z = 1 := by
  obtain ⟨t,occ,tw,sm⟩ := trace_label h p hs hp
  obtain ⟨f,n⟩ := unit_in_product (sign_square h).some (sign_iso s).some occ
  obtain ⟨sq⟩ := central_square h s
  let : (tensorLeft z.rep).IsEquivalence :=
    (tensorLeftEquivalenceOfInverse sq sq).isEquivalence_functor
  let : Simple (z.rep ⊗ t.rep) := simple_obj (tensorLeft z.rep) t.rep
  have d : ribbonSimpleDimension (R) z = 1 := by
    rw [simple_size h p hs hp]
    obtain ⟨u,g,a,b,c⟩ := s
    simp [size,light,heavy,u,g,a,b,c]
  have y := twist_mul_sMatrix (R) z t
  rw [tw,mul_one,sMatrix_swap,sm z s,untwisted p hs n,
    ribbonTrace_id_eq_pivotalDimension,pivotalDimension_tensor] at y
  change twistScalar ℂ (R) z * ribbonSimpleDimension (R) t =
    ribbonSimpleDimension (R) z * ribbonSimpleDimension (R) t at y
  rw [d] at y
  exact mul_right_cancel₀ (ribbonSimpleDimension_ne_zero (R) t) y

include h hs hp in
theorem central_self {z : L} (s : (r z).IsSign) :
    (β_ z.rep z.rep).hom = 𝟙 _ := by
  let : FusionCategory ℂ (Center C) := FusionCategory.ofExisting ℂ _
  let : BraidedFusionCategory ℂ (Center C) := BraidedFusionCategory.ofExisting ℂ _
  have pos : PositiveRibbon (R) := fun i => by rw [simple_size h p hs hp,central_size h]
  have dim : fusionFPDim ℂ z.rep = 1 := by
    rw [central_size h]
    obtain ⟨u,g,a,b,c⟩ := s
    simp [size,light,heavy,u,g,a,b,c]
  rw [pos.self_braiding_eq_twist z dim,central_twist h p hs hp s,one_smul]

end CatLib.RankFive.Izumi
