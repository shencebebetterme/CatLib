/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:03:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductMarking
public import CatLib.FusionCategory.Grading.FixedExtension

/-! # Balanced product comparisons preserve the prescribed marking -/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P Q : PicardMultiplication k G B}
    {a : P.CoherentReassociation} {b : Q.CoherentReassociation}

namespace ProductIso
variable (j : P.ProductIso Q) (w : j.Intertwines a.val b.val)
local notation "J" => CoherentReassociation.marking a
local notation "K" => CoherentReassociation.marking b
local notation "U" => 𝟙_ a.pieces
local notation "V" => 𝟙_ b.pieces
local notation "F" => CategoryTheory.Equivalence.functor
  (HomogeneousSystem.Comparison.equiv (ProductMap.piecesComparison (ProductIso.toProductMap j) w))


@[reassoc] theorem unitIso_action_μ (T : B) (x : a.pieces) :
    (b.left T ((F).obj x)).hom ≫ (j.unitIso w T).hom ▷ (F).obj x ≫ μ (F) ((J).obj T) x =
    (j.act T x).hom ≫ (F).map (a.left T x).hom := by
  rw [← Category.assoc,← j.unitIso_action,Category.assoc,Category.assoc,δ_μ,Category.comp_id]

theorem unitIso_tensor (T S : B) :
    ((j.unitIso w T).hom ⊗ₘ (j.unitIso w S).hom) ≫
      μ (F) ((J).obj T) ((J).obj S) ≫ (F).map (μ (J) T S) =
    μ (K) T S ≫ (j.unitIso w (T ⊗ S)).hom := by
  apply (cancel_epi (b.left T ((K).obj S)).hom).mp
  let R : b.pieces ⥤ b.pieces := Q.translateLeft T
  let L : a.pieces ⥤ a.pieces := P.translateLeft T
  have n : R.map (j.unitIso w S).hom ≫ (b.left T ((F).obj ((J).obj S))).hom =
      (b.left T ((K).obj S)).hom ≫ (K).obj T ◁ (j.unitIso w S).hom :=
    (b.unitMove T).leftIso_natural _ _
  have d : R.map ((F).map (a.unitMark S).hom) ≫ (j.act T ((J).obj S)).hom =
      (j.act T ((P.translateLeft S).obj (U))).hom ≫ (F).map (L.map (a.unitMark S).hom) :=
    j.act_right T (a.unitMark S).hom
  rw [tensorHom_def',Category.assoc,← reassoc_of% n,j.unitIso_action_μ_assoc,
    ← (F).map_comp,a.left_mark,b.left_mark_assoc]
  simp only [unitIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,
    Iso.hom_inv_id_assoc,R.map_comp]
  erw [reassoc_of% d,← (F).map_comp,← L.map_comp_assoc,Iso.hom_inv_id,
    L.map_id,Category.id_comp,(F).map_comp,j.act_assoc_assoc,Q.leftActComp_natural_assoc]

theorem markingIso_monoidal : (j.markingIso w).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro T S
  rw [Functor.LaxMonoidal.comp_μ]
  exact (j.unitIso_tensor w T S).symm

end ProductIso
end CatLib.PicardMultiplication

namespace CatLib.FusionGrading.FixedExtension
universe u
open CategoryTheory PicardMultiplication
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    (X Y : FixedExtension k G B)

/-- A balanced product comparison preserving the reassociation determines
an equivalence over B. No extra condition on its neutral component is needed. -/
theorem equivalent_of_productIso (j : X.2.products.ProductIso Y.2.products)
    (w : j.Intertwines X.2.associator.val Y.2.associator.val) :
    X.Equivalent Y := by
  refine ⟨j.toProductMap.piecesComparison w,MonoidallyIsomorphic.symm ?_⟩
  exact ⟨j.markingIso w,j.markingIso_monoidal w⟩

end CatLib.FusionGrading.FixedExtension
