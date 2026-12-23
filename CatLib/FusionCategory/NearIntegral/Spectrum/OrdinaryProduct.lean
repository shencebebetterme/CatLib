/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:26:06 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.SignedInverse
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity
public import CatLib.FusionCategory.NearIntegral.Spectrum.Oriented

/-! # Tensoring ordinary central lifts with the Galois partner -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1200000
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

namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ

namespace Column
variable (W : Column ρ p m z)
include W

local notation "Z" => fun i j : L =>
  (fusionMultiplicity ℂ z.rep (SimpleClass.rep i) (SimpleClass.rep j) : ℤ)

omit W [Fintype (SimpleClass C)] in
theorem product_dim (i : L) :
    ∑ j : L, (Z i j : ℂ) * D j = D z * D i := by
  have w := pivotalDimension_tensor ℂ (centerPivotal p) z.rep i.rep
  rw [pivotalDimension_sum_simples] at w
  simp_rw [pivotalDimension_centerPivotal] at w
  simpa only [fusionMultiplicity,Int.cast_natCast] using w

private theorem nonempty_row (i : L) : ∃ j : L, 0 < Z i j := by
  by_contra! no
  have t (j : L) : Z i j = 0 := le_antisymm (no j) (Int.natCast_nonneg _)
  have w := product_dim (p:=p) (z:=z) i
  simp only [t,Int.cast_zero,zero_mul,sum_const_zero] at w
  exact mul_ne_zero (W.nz z) (W.nz i) w.symm

include h
theorem disjoint (i j : L) (b : B i = 0) (a : A j = 0) : Z i j = 0 := by
  have q := gram_eq_fusion i j
  have t : (∑ y : I, coeff i y * coeff j y) = 0 := by
    apply sum_eq_zero
    intro y _
    by_cases e : y = ρ
    · rw [e,show coeff i ρ = 0 by dsimp only at b;exact_mod_cast b,zero_mul]
    rw [show coeff j y = 0 by exact of_not_not fun ne => (positive_mass h e ne).ne' a,mul_zero]
  rw [q] at t
  have w := single_le_sum («f»:=fun k : L => vacuum k * fusionMultiplicity ℂ i.rep k.rep j.rep)
    (fun _ _ => Nat.zero_le _) (mem_univ z)
  rw [t,W.vacuum_one,one_mul] at w
  dsimp only [fusionMultiplicity] at *
  rw [(Linear.homCongr ℂ (Iso.refl j.rep) (β_ z.rep i.rep)).finrank_eq]
  exact_mod_cast Nat.eq_zero_of_le_zero w


theorem ordinary_row (i : L) (b : B i = 0) : ∑ j : L, Z i j = 1 := by
  have pos (l : L) : 1 ≤ ∑ j : L, Z l j := by
    obtain ⟨j,pj⟩ := W.nonempty_row l
    exact (Int.add_one_le_of_lt pj).trans (single_le_sum (f:=Z l)
      (fun _ _ => Int.natCast_nonneg _) (mem_univ j))
  have ai : A i ≠ 0 := fun a => W.nz i (by rw [show D i = _ from decomp h p i,a,b];simp)
  obtain ⟨π,_,_,_,move⟩ := W.signed_rows h
  have t := sum_congr (rfl : (univ : Finset L) = univ) fun k _ => W.signed_inverse h move i k
  rw [sum_comm,sum_ite_eq,ite_eq_left (mem_univ _)] at t
  dsimp only at t ai
  rw [ite_eq_right ai] at t
  refine le_antisymm ?_ (pos i)
  rw [← t]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  split_ifs with a
  · have eq := W.disjoint h i j b a
    dsimp only at eq ⊢
    rw [eq,mul_zero,zero_mul]
  rw [one_mul]
  exact le_mul_of_one_le_right (Int.natCast_nonneg _) (pos _)

theorem ordinary_product (i : L) (b : B i = 0) :
    ∃ j : L, Nonempty (z.rep ⊗ i.rep ≅ j.rep) ∧ A j = A i ∧ B j = m*A i := by
  obtain ⟨j,pj⟩ := W.nonempty_row i
  have q := W.ordinary_row h i b
  have le : Z i j ≤ 1 := (single_le_sum (f:=Z i)
    (fun _ _ => Int.natCast_nonneg _) (mem_univ j)).trans q.le
  have one : Z i j = 1 := by omega
  rw [← sum_erase_add _ _ (mem_univ j),one] at q
  have e : ∑ l ∈ univ.erase j, Z i l = 0 := by omega
  have t (l : L) : Z i l = if l = j then 1 else 0 := by
    split_ifs with a
    · exact a ▸ one
    exact le_antisymm ((single_le_sum (f:=Z i) (fun _ _ => Int.natCast_nonneg _)
      (mem_erase.mpr ⟨a,mem_univ _⟩)).trans e.le) (Int.natCast_nonneg _)
  refine ⟨j,iso_of_simple_multiplicities ℂ _ j (fun l => ?_),?_⟩
  · change fusionMultiplicity ℂ z.rep i.rep l.rep = _
    have w := t l
    dsimp only at w
    split_ifs at * <;> exact_mod_cast w
  have w := product_dim (p:=p) (z:=z) i
  simp only [t,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true] at w
  apply W.independent
  rw [← decomp h p j,w,decomp h p i,b,show pivotalDimension ℂ p z.rep.1 = _ from W.dim]
  push_cast
  ring


local notation "J" => fun i : L => m*A i-B i

theorem product_masses (i : L) :
    (∑ j : L, Z i j * A j) = A i + m*N*B i ∧
    (∑ j : L, Z i j * J j) = -B i := by
  have w := product_dim (p:=p) (z:=z) i
  rw [show D z = _ from W.dim,show D i = _ from decomp h p i] at w
  simp_rw [show ∀ j : L, D j = _ from decomp h p] at w
  have q := W.independent (a:=∑ j : L, Z i j * A j) (b:=∑ j : L, Z i j * B j)
    (c:=A i + m*N*B i) (d:=m*(A i + m*N*B i) + B i) (by
      simp only [Int.cast_sum,Int.cast_mul,Int.cast_add,sum_mul,← sum_add_distrib]
      refine Eq.trans (sum_congr rfl fun j _ => ?_) (w.trans ?_)
      · ring
      have v := h.pivotal_quadratic p
      rw [show (κ : ℂ) = (m : ℂ)*N by exact_mod_cast W.k] at v
      simp only [Int.cast_sum] at v
      linear_combination (m : ℂ)*B i*v)
  refine ⟨q.1,?_⟩
  have e (j : L) : Z i j * J j = m*(Z i j * A j) - Z i j * B j := by
    dsimp only
    ring
  simp_rw [e,sum_sub_distrib,← mul_sum,q.1,q.2]
  ring

/-- An exceptional component forces summands on both sides of the sign split. -/
theorem mixed_support (i : L) (b : 0 < B i) :
    (∃ j : L, A j = 0 ∧ 0 < Z i j) ∧ (∃ j : L, 0 < A j ∧ 0 < Z i j) := by
  obtain ⟨e,t⟩ := W.product_masses h i
  constructor
  · by_contra! no
    apply (neg_lt_zero.mpr b).not_ge
    rw [← t]
    refine sum_nonneg fun j _ => ?_
    rcases (ordinary_nonneg (ρ:=ρ) j).eq_or_lt with a|a
    · have ej := le_antisymm (no j a.symm) (Int.natCast_nonneg _)
      dsimp only at ej ⊢
      rw [ej,zero_mul]
    obtain ⟨π,sg⟩ := W.signed
    rw [show J j = _ from (W.pair_of_pos h j _ (sg j) a).2]
    exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have pos := add_pos_of_nonneg_of_pos (ordinary_nonneg (ρ:=ρ) i)
    (mul_pos (mul_pos W.mp h.mass_positive) b)
  rw [← e] at pos
  obtain ⟨j,_,pj⟩ := (sum_pos_iff_of_nonneg (fun l _ =>
    mul_nonneg (Int.natCast_nonneg _) (ordinary_nonneg (ρ:=ρ) l))).mp pos
  exact ⟨j,pos_of_mul_pos_right pj (Int.natCast_nonneg _),
    pos_of_mul_pos_left pj (ordinary_nonneg j)⟩

/-- A central simple restricts to the ordinary part precisely when its
product with the conjugate of the unit is simple. -/
theorem simple_product_iff (i : L) : Simple (z.rep ⊗ i.rep) ↔ coeff i ρ = 0 := by
  constructor
  · intro hi
    by_contra ne
    obtain ⟨⟨j,a,pj⟩,⟨k,t,pk⟩⟩ := W.mixed_support h i (by dsimp only;exact_mod_cast Nat.pos_of_ne_zero ne)
    have iso (l : L) (pl : 0 < Z i l) : Nonempty (l.rep ≅ z.rep ⊗ i.rep) := by
      obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
        (show 0 < fusionMultiplicity ℂ z.rep i.rep l.rep by dsimp only at pl; exact_mod_cast pl)
      let := (isIso_iff_nonzero f).mpr hf
      exact ⟨asIso f⟩
    obtain ⟨ej⟩ := iso j pj
    obtain ⟨ek⟩ := iso k pk
    have eq : j = k := by
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨ej ≪≫ ek.symm⟩
    exact t.ne' (eq ▸ a)
  intro b
  obtain ⟨j,⟨e⟩,_⟩ := W.ordinary_product h i (by dsimp only;exact_mod_cast b)
  exact Simple.of_iso e


omit h W [Fintype (SimpleClass (Center C))] [Fintype (SimpleClass C)] in
private theorem single_row {i j : L} (e : z.rep ⊗ i.rep ≅ j.rep) (l : L) :
    Z i l = if l = j then 1 else 0 := by
  dsimp only [fusionMultiplicity]
  rw [(Linear.homCongr ℂ (Iso.refl l.rep) e).finrank_eq,simpleClass_hom_finrank]
  split_ifs <;> simp

/-- The opposite extreme of the dimension ratio consists precisely of
the simple products with z. -/
theorem partner_iff (j : L) :
    B j = m*A j ↔ ∃ i : L, B i = 0 ∧ Nonempty (z.rep ⊗ i.rep ≅ j.rep) := by
  constructor
  · intro bj
    obtain ⟨π,_,_,ae,move⟩ := W.signed_rows h
    obtain ⟨i,rfl⟩ := π.surjective j
    have ai : A i ≠ 0 := by
      intro a
      apply W.nz (π i)
      rw [show D (π i) = _ from decomp h p (π i),bj,← ae i,a]
      simp
    have t := move i (u)
    simp only [sMatrix_swap (ribbonCenterOfSpherical ℂ p W.hs) _ (u),sMatrix_vacuum,
      ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq,ite_eq_right ai,one_mul] at t
    have bi : B i = 0 := by
      have eq := (W.pair_of_pos h i (π i) (.inl t) (lt_of_le_of_ne
        (ordinary_nonneg i) (Ne.symm ai))).2
      rw [bj,← ae i] at eq
      exact sub_eq_self.mp eq
    obtain ⟨l,⟨e⟩,al,_⟩ := W.ordinary_product h i bi
    have iso : Nonempty (z.rep ⊗ (π l).rep ≅ (π i).rep) := by
      refine iso_of_simple_multiplicities ℂ _ _ fun k => ?_
      have w := W.signed_inverse h move i k
      simp only [single_row e,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq',
        mem_univ,ite_true,al,ite_eq_right ai,one_mul] at w
      change fusionMultiplicity ℂ z.rep (π l).rep k.rep = _
      rw [eq_comm (a:=k)]
      split_ifs at * <;> exact_mod_cast w
    refine ⟨π l,?_,iso⟩
    dsimp only
    rw [(W.simple_product_iff h (π l)).mp (Simple.of_iso iso.some)]
    simp
  rintro ⟨i,b,⟨e⟩⟩
  obtain ⟨l,⟨el⟩,al,bl⟩ := W.ordinary_product h i b
  have eq : j = l := by
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e.symm ≪≫ el⟩
  rw [eq,bl,al]

end Column
end Spectrum
end CatLib.IsNearIntegralAt
