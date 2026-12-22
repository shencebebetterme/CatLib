/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:40:08 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.ExceptionalPair

/-! # Central induction in rank eight -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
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

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

local notation "U" => centralInductionObj ℂ (𝟙_ C)

local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C:=C)
local notation "S" => inducedUnitSupport (C:=C)

namespace Eight
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1

/-- The five constituents of induction, their masses and the object
obtained from the exceptional block of the multiplicity-two summand. -/
structure Pattern where
  pair : ExceptionalPair (ρ:=ρ) p
  i : L
  j : L
  k : L
  χ : K →+* ℂ
  ξ : K →+* ℂ
  two : vacuum i = 2
  row : Line p j χ
  col : Line p k ξ
  ja : j ≠ pair.a
  jb : j ≠ pair.b
  ka : k ≠ pair.a
  kb : k ≠ pair.b
  jk : j ≠ k
  rest : (((S).erase pair.a).erase pair.b).erase i = {j,k}
  t : ℤ
  b : ℤ
  c : ℤ
  tp : 0 < t
  bp : 0 < b
  cp : 0 < c
  td : t ∣ N
  bd : b ∣ N
  cd : c ∣ N
  ti : (N : ℂ) * D i = (t : ℂ) * G
  bj : (N : ℂ) * D j = (b : ℂ) * G
  ck : (N : ℂ) * D k = (c : ℂ) * G
  Y : C
  mass : ordinaryMass ρ Y = t
  central : ∀ l : I, l ≠ ρ → Nonempty (Y ⊗ l.rep ≅ l.rep ⊗ Y)
  bound : ∀ l : I, l ≠ ρ → 2 * Module.finrank ℂ (l.rep ⟶ Y) ≤ fusionMultiplicity ℂ l.rep ρ.rep ρ.rep

theorem mem (b : L) (v : 0 < vacuum b) : b ∈ S :=
  mem_filter.mpr ⟨mem_univ _,by rw [vacuum_induction]; exact v.ne'⟩

include h in
theorem pattern (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (rank : Nat.card (I) = 8) (bad : ¬ IsMulCommutative (K)) :
    Nonempty (Pattern (ρ:=ρ) p) := by
  obtain ⟨P⟩ := h.exceptional_pair p hs irr
  rw [commutative_iff_multiplicity_free p] at bad
  push Not at bad
  obtain ⟨i,v⟩ := bad
  rw [vacuum_induction] at v
  have a := P.left.one
  have b := P.right.one
  have ma := mem P.a (by omega)
  have mb := mem_erase.mpr ⟨P.ne.symm,mem P.b (by omega)⟩
  have mi : i ∈ ((S).erase P.a).erase P.b := mem_erase.mpr ⟨by rintro rfl; omega,
    mem_erase.mpr ⟨by rintro rfl; omega,mem _ (by omega)⟩⟩
  let R := (((S).erase P.a).erase P.b).erase i
  have hi := (h.repetition_bound irr i v).1
  have two : vacuum i = 2 := by nlinarith
  have q := support_norm (C := C)
  rw [← sum_erase_add _ _ ma,← sum_erase_add _ _ mb,← sum_erase_add _ _ mi,two,a,b,rank] at q
  have count : ∑ l ∈ R, vacuum l * vacuum l = 2 := by unfold R; omega
  have one (l) (hl : l ∈ R) : vacuum l = 1 := by
    have nz := (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hl).2).2).2).2
    rw [vacuum_induction] at nz
    have w := single_le_sum (f:=fun z => vacuum z * vacuum z) (fun _ _ => Nat.zero_le _) hl
    rw [count] at w
    nlinarith [Nat.pos_of_ne_zero nz]
  have size : R.card = 2 := by
    rw [← count]
    have e : ∑ _l ∈ R, (1 : ℕ) = ∑ l ∈ R, vacuum l * vacuum l :=
      sum_congr rfl fun l hl => by rw [one l hl,one_mul]
    simpa using e
  obtain ⟨j,k,jk,rest⟩ := card_eq_two.mp size
  have hj : j ∈ R := by simp [rest]
  have hk : k ∈ R := by simp [rest]
  have ja := (mem_erase.mp (mem_erase.mp (mem_erase.mp hj).2).2).1
  have jb := (mem_erase.mp (mem_erase.mp hj).2).1
  have ka := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).1
  have kb := (mem_erase.mp (mem_erase.mp hk).2).1
  obtain ⟨χ,r⟩ := line_exists p j (one _ hj)
  obtain ⟨ξ,s⟩ := line_exists p k (one _ hk)
  obtain ⟨t,tp,td,ti,Y,m,c,w⟩ := h.annihilated_mass p hs irr i (by omega) (h.repeated_zero p hs irr i v)
  obtain ⟨u,up,ud,uj,_⟩ := h.annihilated_mass p hs irr j (by rw [one _ hj]; decide)
    (fun f => by rw [← transferRepresentation_of,r.act,P.exhaust _ _ r ja jb]; exact zero_smul ℂ f)
  obtain ⟨v',vp,vd,vk,_⟩ := h.annihilated_mass p hs irr k (by rw [one _ hk]; decide)
    (fun f => by rw [← transferRepresentation_of,s.act,P.exhaust _ _ s ka kb]; exact zero_smul ℂ f)
  rw [two] at w
  exact ⟨⟨P,i,j,k,χ,ξ,two,r,s,ja,jb,ka,kb,jk,rest,t,u,v',tp,up,vp,td,ud,vd,ti,uj,vk,Y,m,c,w⟩⟩

end Eight

end CatLib.IsNearIntegralAt
