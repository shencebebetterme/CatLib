/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:12:38 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionBlock
public import CatLib.FusionCategory.NearIntegral.Basic

/-! # Separating the exceptional summand of central induction

The projection onto ρ ⊗ 1 ⊗ ρ* is compatible with ordinary crossings
and with the transfers of ordinary simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open FusionCenter InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
variable {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
variable (p : PivotalStructure C)
set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

def cut (i : I) : U.1 ⟶ U.1 := biproduct.π (W) i ≫ biproduct.ι (W) i

theorem cut_idem (i : I) : cut i ≫ cut i = cut i := by simp [cut]

private theorem map_cut (F H : C ⥤ C) [F.Additive] [H.Additive]
    (f : F.obj U.1 ⟶ H.obj U.1)
    (hz : ∀ i j : I, ¬ (i = ρ ↔ j = ρ) →
      F.map (biproduct.ι (W) i) ≫ f ≫ H.map (biproduct.π (W) j) = 0) :
    F.map (cut ρ) ≫ f = f ≫ H.map (cut ρ) := by
  have one (T : C ⥤ C) [T.Additive] : ∑ i : I, T.map (cut i) = 𝟙 (T.obj U.1) := by
    rw [← T.map_sum]
    unfold cut
    rw [biproduct.total]
    exact T.map_id _
  have zero (i j : I) (ne : ¬ (i = ρ ↔ j = ρ)) :
      F.map (cut i) ≫ f ≫ H.map (cut j) = 0 := by
    rw [cut,cut,F.map_comp,H.map_comp,Category.assoc,← Category.assoc f,← Category.assoc _ _ (H.map (biproduct.ι (W) j)),
      hz _ _ ne]
    simp
  calc
    _ = F.map (cut ρ) ≫ f ≫ H.map (cut ρ) := by
      conv_lhs => rw [← Category.comp_id f,← one H,Preadditive.comp_sum,Preadditive.comp_sum]
      exact sum_eq_single_of_mem ρ (mem_univ _) fun j _ n => zero _ _ (by simp [n])
    _ = _ := by
      conv_rhs => rw [← Category.id_comp f,← one F,Preadditive.sum_comp,Preadditive.sum_comp]
      symm
      rw [sum_eq_single_of_mem ρ (mem_univ _),Category.assoc]
      intro i _ n
      rw [Category.assoc]
      exact zero _ _ (by simp [n])

include h in
theorem product_grade (a b i : I) (n : fusionMultiplicity ℂ a.rep b.rep i.rep ≠ 0) :
    (a ≠ ρ → (i = ρ ↔ b = ρ)) ∧ (b ≠ ρ → (i = ρ ↔ a = ρ)) := by
  have cl (ha : a ≠ ρ) (hb : b ≠ ρ) : i ≠ ρ := by
    obtain ⟨S,u⟩ := h
    exact (u _).mp (S.mul _ _ _ ((u _).mpr ha) ((u _).mpr hb) n)
  constructor
  · intro ha
    exact ⟨fun hi => by_contra fun hb => cl ha hb hi,fun e => by
      subst b
      exact by_contra fun ne => n (h.no_other_constituent ha ne)⟩
  · intro hb
    refine ⟨fun hi => by_contra fun ha => cl ha hb hi,?_⟩
    rintro rfl
    by_contra ne
    apply n
    have e := congrArg (fun x => (fusionClassBasis ℂ).repr x i) (h.basedRing.exceptional_mul hb)
    rw [map_zsmul] at e
    simpa [show (fusionBasedRingData (C:=C) ℂ).basis = fusionClassBasis (C:=C) ℂ from rfl,
      fusionClassBasis_mul_coeff,Finsupp.single_eq_of_ne ne] using e

include h in
theorem cut_transfer {a : I} (ha : a ≠ ρ) :
    cut ρ ≫ (transferEnd ℂ p a.rep).f = (transferEnd ℂ p a.rep).f ≫ cut ρ := by
  apply map_cut (ρ:=ρ) (𝟭 C) (𝟭 C) (transferEnd ℂ p a.rep).f
  intro i j hn
  apply transfer_block_zero
  intro f
  by_contra nf
  exact hn ((h.product_grade _ _ _
    (Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,nf⟩))).2 ha)

include h in
theorem cut_crossing {a : I} (ha : a ≠ ρ) :
    cut ρ ▷ a.rep ≫ (U.2.β a.rep).hom = (U.2.β a.rep).hom ≫ a.rep ◁ cut ρ := by
  apply map_cut (ρ:=ρ) (tensorRight a.rep) (tensorLeft a.rep) (U.2.β a.rep).hom
  intro i j hn
  apply endCrossing_block_zero
  intro f
  by_contra nf
  exact hn ((h.product_grade _ _ _
    (Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,nf⟩))).1 ha)

end CatLib.IsNearIntegralAt
