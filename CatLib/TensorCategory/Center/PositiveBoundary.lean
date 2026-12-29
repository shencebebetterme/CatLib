/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:29:01 +08:00
-/
module

public import CatLib.TensorCategory.Center.PositiveClasses

/-! # Comparison of the two Picard boundaries with a balancing twist -/

@[expose] public section
noncomputable section
namespace CatLib.PositiveAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open MonoidallyIsomorphic FusionCenter DualModuleCategory BraidedAutEquivClass
open Functor.LaxMonoidal
set_option maxHeartbeats 1700000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false

section
open BraidedCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "O" => CenterOpposite.functor C
local notation "U" => Center.forget Cᴹᵒᵖ

theorem compare_sections (t : BraidingTwist C) :
    MonoidallyIsomorphic (sectionRight C) (((N) ⋙ O) ⋙ U) := by
  let i : sectionRight C ≅ ((N) ⋙ O) ⋙ U := NatIso.ofComponents (fun X => (t.θ.app X).mop)
    (by intro X Y f; exact Quiver.Hom.unmop_inj (t.θ.hom.naturality f))
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => ?_⟩
  apply Quiver.Hom.unmop_inj
  change (𝟙 _ ≫ (μ (O) ((P).obj X) ((P).obj Y)).f.unmop ≫ 𝟙 _) ≫ t.θ.hom.app (X ⊗ Y) =
    (t.θ.hom.app Y ⊗ₘ t.θ.hom.app X) ≫ 𝟙 _ ≫ (μ (O) ((N).obj X) ((N).obj Y)).f.unmop ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id,Category.id_comp,Category.comp_id,
    CenterOpposite.μ_unmop,CenterOpposite.μ_unmop,t.tensor]
  change (β_ X Y).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ _ = _ ≫ (β_ Y X).hom
  erw [Category.assoc,Iso.inv_hom_id_assoc,braiding_naturality]
  rfl
end

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C]
local notation "P" => Center.ofBraided C
open PositiveAction
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight

local notation "N" => reverseBraided (A := C)
local notation "O" => CenterOpposite.functor C
local notation "U" => Center.forget Cᴹᵒᵖ

variable (M : PicardModule k C)
local notation "R" => M.morita.dual.equiv.functor
local notation "E" => M.morita.transport.equiv
local notation "J" => centerAction C M.carrier k
local notation "V" => Center.forget (DualModuleCategory C M.carrier k)

/-- The comparison using the inverse of left-to-right transport. -/
theorem inverse_comparison :
    letI := (E).inverseMonoidal
    MonoidallyIsomorphic ((E).inverse ⋙ J ⋙ V) ((O) ⋙ U ⋙ R) := by
  let := (E).inverseMonoidal
  have a : MonoidallyIsomorphic ((J) ⋙ V) ((E).functor ⋙ (O) ⋙ U ⋙ R) :=
    (M.morita.dual.selected_comparison.whiskerRight _).trans <| (assoc _ _ _).trans <|
      ((induction_forget (R)).whiskerLeft _).trans (assoc _ _ _)
  let L := (O) ⋙ U ⋙ R
  have b : MonoidallyIsomorphic (𝟭 _ ⋙ L) L :=
    ⟨L.leftUnitor,inferInstanceAs (NatTrans.IsMonoidal L.leftUnitor.hom)⟩
  exact (a.whiskerLeft _).trans <| (assoc _ _ _).symm.trans <| ((counit (E)).whiskerRight L).trans b

theorem boundary_eq (t : BraidingTwist C) :
    restrictionHom k C M.positiveSymmetry = restrictionHom k C M.symmetry := by
  obtain ⟨G,S,e,f,h⟩ := restricts_negative M.positiveSymmetry
  have r := (restricts_of_iff (N) M.morita.transport.symm S).mp
    ⟨G,S,e.trans (of_symm M.morita.transport).symm,rfl,h⟩
  let := (E).inverseMonoidal
  let : S.equiv.functor.Monoidal := S.braided.toMonoidal
  let monJ : ((J) ⋙ V).Monoidal := inferInstance
  let monN : ((N) ⋙ (J) ⋙ V).Monoidal := inferInstance
  let monS : (S.equiv.functor ⋙ (N) ⋙ (J) ⋙ V).Monoidal := inferInstance
  have last := (r.whiskerRight ((J) ⋙ V)).trans (assoc S.equiv.functor (N) ((J) ⋙ V))
  rw [← f]
  apply (inductionStabilizer_boundary k M.invertible t S).mp
  exact (dual_positive M.positiveTest).trans <|
    ((compare_sections t).whiskerRight (R)).trans <| (assoc ((N) ⋙ O) (U) (R)).trans <|
    (assoc (N) (O) ((U) ⋙ R)).trans <| ((inverse_comparison M).symm.whiskerLeft (N)).trans <|
    (assoc (N) (E).inverse ((J) ⋙ V)).symm.trans <|
    last

theorem class_boundary_eq [IsAlgClosed k] (t : BraidingTwist C) (x : PicardClasses k C) :
    PicardClasses.positiveBoundary k C x = PicardClasses.boundary k C x :=
  Quotient.inductionOn x fun m => boundary_eq m t

end CatLib.PositiveAction
