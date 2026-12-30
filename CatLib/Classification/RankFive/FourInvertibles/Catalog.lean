/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:26:55 +08:00
-/
module

public import CatLib.Classification.RankFive.FourInvertibles.Lines
public import CatLib.Classification.RankFive.Commutativity
public import CatLib.Classification.Modular.Pointed
public import CatLib.FusionCategory.Grothendieck.CategoryRelabeling
public import CatLib.Models.TambaraYamagami.Catalog

/-! # Numbering the two order-four near groups

The pointed part carries the group law of the skeleton units.
Consequently the Tambara–Yamagami labelings also work here, with
only the exceptional cubic coefficient changed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.FourInvertibles
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open ClosedSimpleClasses IsNearIntegralAt
open InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
open FusionTable TambaraYamagami

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C}
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "P" => invertibles ℂ C
local notation "U" => fusionUnitClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := Center C) ℂ
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)


variable (rank : Fintype.card (SimpleClass C) = 5)
    (mem : ∀ i : SimpleClass C, (invertibles ℂ C).mem i ↔ i ≠ ρ)
    {H : Type*} [AddGroup H] [DecidableEq H]
    (f : Multiplicative H ≃* (Skeleton C)ˣ)

private def index (ρ : I) : Label H → I
  | .grp a => point (f (Multiplicative.ofAdd a))
  | .duality => ρ

include mem in
omit [DecidableEq H] [Fintype (SimpleClass C)] in
private theorem index_injective : Function.Injective (index f ρ) := by
  rintro (a|_) (b|_) e
  · exact congrArg Label.grp (Multiplicative.ofAdd.injective
      (f.injective (point_injective e)))
  · exact False.elim (point_ne mem _ e)
  · exact False.elim (point_ne mem _ e.symm)
  · rfl

include rank mem f in
private theorem numbered (l : Fin 5 ≃ Label H) (t : FusionTable 5) (k : κ = 4)
    (rule : ∀ i j s, t i j s =
      if l i = .duality ∧ l j = .duality ∧ l s = .duality then 4 else
        TambaraYamagami.table l i j s) : Relabels (categoryRule ℂ C) t := by
  let e : Fin 5 ≃ I := Equiv.ofBijective (index f ρ ∘ l)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(index_injective mem f).comp l.injective,(Fintype.card_fin _).trans rank.symm⟩)
  apply relabels_iff_exists_categoryTable.mpr
  refine ⟨e,?_⟩
  have near : IsNearIntegralAt ℂ ρ := ⟨_,mem⟩
  have pt : ∀ i : I, i ≠ ρ → IsTensorInvertible i.rep := fun i => (mem i).mpr
  let g (a : H) := f (Multiplicative.ofAdd a)
  have mult (a b : H) (i : I) :
      fusionMultiplicity ℂ (point (g a)).rep (point (g b)).rep i.rep =
        if i = point (g (a+b)) then 1 else 0 := by
    unfold fusionMultiplicity
    have eq : g (a+b) = g a * g b := map_mul f _ _
    rw [(Linear.homCongr ℂ (Iso.refl _) (product _ _)).finrank_eq,eq,
      simpleClass_hom_finrank]
  have inj : Function.Injective (fun a => point (g a)) :=
    point_injective.comp (f.injective.comp Multiplicative.ofAdd.injective)
  funext i j s
  rw [rule]
  change fusionMultiplicity ℂ (index f ρ (l i)).rep (index f ρ (l j)).rep
    (index f ρ (l s)).rep = _
  unfold TambaraYamagami.table
  cases l i <;> cases l j <;> cases l s <;>
    simp only [index,show ∀ a, f (Multiplicative.ofAdd a) = g a from fun a => rfl,
      reduceCtorEq,false_and,and_false,and_self,ite_false,ite_true,
      fusion_grp_grp_grp,fusion_grp_grp_duality,fusion_grp_duality_grp,
      fusion_grp_duality_duality,fusion_duality_grp_grp,fusion_duality_grp_duality,
      fusion_duality_duality_grp]
  · rw [mult,inj.eq_iff]
    split_ifs <;> grind
  · rw [mult,ite_eq_right (Ne.symm (point_ne mem _))]
  · exact near.no_other_constituent (point_ne mem _) (point_ne mem _)
  · exact near.ordinary_one pt (point_ne mem _)
  · rw [multiplicity_comm rank]
    exact near.no_other_constituent (point_ne mem _) (point_ne mem _)
  · rw [multiplicity_comm rank]
    exact near.ordinary_one pt (point_ne mem _)
  · exact_mod_cast (near.square_multiplicity (point_ne mem _)).trans
      (fusionFPDim_rep_of_invertible ℂ _ (point_invertible _))
  · exact k

include rank mem in
theorem catalog (size : Nat.card (Skeleton C)ˣ = 4) (k : κ = 4) :
    Relabels (categoryRule ℂ C) (RankFive.table .nearGroupC4) ∨
    Relabels (categoryRule ℂ C) (RankFive.table .nearGroupKlein) := by
  let : Finite (Skeleton C)ˣ := Nat.finite_of_card_ne_zero (by omega)
  rcases (ModularData.nonempty_mulEquiv_of_card_le_five (Skeleton C)ˣ).2.2.1 size
    with e|e
  · exact Or.inl (numbered rank mem e.some.symm cyclicFourLabels _ k (by decide +kernel))
  · exact Or.inr (numbered rank mem e.some.symm kleinFourLabels _ k (by decide +kernel))

end CatLib.RankFive.FourInvertibles
