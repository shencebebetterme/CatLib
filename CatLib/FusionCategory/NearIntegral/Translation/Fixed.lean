/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:10:06 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Translation.Projection
public import CatLib.FusionCategory.NearIntegral.Translation.Intertwiner

/-! # The ordinary dimension of the fixed space is one -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 16000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 160
open InducedUnit CharacterProjector
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

local notation "U" => centralInductionObj ℂ (𝟙_ C)


local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
local notation "u" => fusionUnitClass (C:=C) ℂ


/-- A fixed vector in the exceptional summand of the induction end. -/
def BlockFixed (ρ : SimpleClass C) {X : C} (t : X ⟶ (W) ρ) : Prop :=
  ∀ i : I, i ≠ ρ →
    t ≫ biproduct.ι (W) ρ ≫ (transferEnd ℂ p i.rep).f ≫ biproduct.π (W) ρ =
      pivotalDimension ℂ p i.rep • t

include h in
theorem fixed_mass (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) :
    ∃ Y : C, ordinaryMass ρ Y = 1 ∧
      (N : ℤ) * Module.finrank ℂ (ρ.rep ⟶ Y) = κ ∧
      ∀ (X : C) (t : X ⟶ (W) ρ), t ≠ 0 → BlockFixed p ρ t → 0 < Module.finrank ℂ (X ⟶ Y) := by
  obtain ⟨e,idm,tr,fix⟩ := h.fixed_projection p hs
  obtain ⟨Y,i,r,ir,ri⟩ := IsIdempotentComplete.idempotents_split _ _ idm
  have d : pivotalScalarTrace ℂ p ((W) ρ) e = pivotalDimension ℂ p Y := by
    rw [← ri,pivotalScalarTrace_cyclic,ir]
    change quantumDimension ℂ (𝟙 _ ≫ p.iso.hom.app Y) = _
    rw [Category.id_comp]
    rfl
  rw [d,h.dimension_mass p Y,h.pivotal_quadratic] at tr
  obtain ⟨σ,ne,_⟩ := h.swap_roots p irr
  have q := congrArg σ tr
  simp only [map_mul,map_add,map_intCast,map_natCast] at q
  have b : (N : ℂ) * Module.finrank ℂ (ρ.rep ⟶ Y) = κ := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination q - tr
  have a : (ordinaryMass ρ Y : ℂ) = 1 := by
    apply mul_left_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast h.mass_positive.ne')
    linear_combination tr - x * b
  refine ⟨Y,by exact_mod_cast a,by exact_mod_cast b,?_⟩
  intro X t nt v
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨t ≫ r, fun z => nt ?_⟩
  rw [← fix X t v,← ri,← Category.assoc,z,zero_comp]

include h in
theorem fixed_vanishing (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (unit : ∃ t : (u).rep ⟶ (W) ρ, t ≠ 0 ∧ BlockFixed p ρ t)
    (a : I) (ha : a ≠ ρ) (hu : a ≠ (u)) (t : a.rep ⟶ (W) ρ) (v : BlockFixed p ρ t) : t = 0 := by
  let : Nonempty (I) := ⟨ρ⟩
  by_contra z
  obtain ⟨Y,e,_,fix⟩ := h.fixed_mass p hs irr
  obtain ⟨w,nw,vw⟩ := unit
  have du : (u) ≠ ρ := by obtain ⟨S,m⟩ := h; exact (m _).mp S.unit
  let f := fun i : I => (Module.finrank ℂ (i.rep ⟶ Y) : ℤ) * n i
  have pos (i : I) (hi : i ≠ ρ) (r : i.rep ⟶ (W) ρ) (nr : r ≠ 0) (fr : BlockFixed p ρ r) :
      0 < f i := by
    have q := fusionFPDim_rep_pos ℂ i
    rw [h.fusion_natural hi] at q
    unfold f
    exact mul_pos (by exact_mod_cast fix _ r nr fr) (by dsimp only; exact_mod_cast q)
  have low := sum_le_sum_of_subset_of_nonneg (f:=f)
    (show ({a,u} : Finset I) ⊆ univ.erase ρ by
      intro j hj
      rcases mem_insert.mp hj with rfl|w
      · exact mem_erase.mpr ⟨ha,mem_univ _⟩
      exact mem_erase.mpr ⟨(mem_singleton.mp w).trans_ne du,mem_univ _⟩)
    (fun i _ _ => by unfold f; dsimp only; positivity)
  rw [sum_insert (by simpa using hu),sum_singleton] at low
  change (∑ i ∈ univ.erase ρ, f i) = 1 at e
  have := pos a ha t z v
  have := pos _ du w nw vw
  omega


include h in
/-- A nonidentity ordinary simple does not admit a right module
transformation from its left translation to the identity. -/
theorem intertwiner_zero (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (a : I) (ha : a ≠ ρ) (hu : a ≠ (u)) (f : a.rep ⊗ ρ.rep ⟶ ρ.rep)
    (hf : Intertwines ρ f) : f = 0 := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  apply curryAt_zero
  apply h.fixed_vanishing p hs irr _ a ha hu _ (h.intertwines_transfer p hf)
  let e : (u).rep ≅ 𝟙_ C := fusionUnitClassRepIso ℂ
  let g := e.hom ▷ ρ.rep ≫ (λ_ ρ.rep).hom
  refine ⟨curryAt ρ g,fun z => ?_,h.intertwines_transfer p ?_⟩
  · exact id_nonzero ρ.rep ((IsIso.inv_hom_id g).symm.trans
      ((congrArg (inv g ≫ ·) (curryAt_zero z)).trans (comp_zero)))
  intro i _ b
  unfold g
  rw [whisker_exchange_assoc e.hom b,leftUnitor_naturality]
  monoidal

end CatLib.IsNearIntegralAt
