/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:06:29 +08:00
-/
module

public import CatLib.Classification.RankFive.SignedRank
public import CatLib.NumberTheory.QuadraticIntegerCoordinates

/-! # Ordering the quadratic character pairs

If descent fails in a quadratic field, both dimension rows and the
complement are moved in pairs. Their two mass functions separate the
signed characters, hence every signed character value belongs to the
same real quadratic field.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "K" => (R →+* ℂ)
local notation "πq" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

attribute [local instance] fusionCategory_center FusionCategory.center
open FusionCenter.Restriction SphericalCharacter
set_option synthInstance.maxSize 4096

variable [Fintype (SimpleClass (Cover C))]
local notation "S" => coverPivotal_spherical C
local notation "A" => centralClass (P) (S)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "J" => (characterPerm R)
local notation "E" => f (e)

local notation "L" => dimensionField C
local notation "π₂" => (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 5))
open QuadraticCharacter


variable (C)

/-- Ordering by increasing mass within each conjugate pair. -/
structure QuadraticRows where
  γ : G
  p : SignedDeficit C γ
  deg : Module.finrank ℚ (dimensionField C) = 2
  labels : Fin 5 ≃ K
  τ : G
  unit : labels 0 = e
  sep : p.profile.Separated
  action (j : Fin 5) : J τ (labels j) = labels (π₂ j)
  ordered : p.profile.q (labels 2) < p.profile.q (labels 3)
  outside : labels 2 ∈ p.profile.orbitᶜ
  fixed (σ : G) : J σ (labels 4) = labels 4

variable {C}

theorem SignedDeficit.quadratic_rows {γ : G} (p : SignedDeficit C γ)
    (deg : Module.finrank ℚ (dimensionField C) = 2) : Nonempty (QuadraticRows C) := by
  obtain ⟨sep,l,τ,h0,move,lt,out,fix,_⟩ :=
    p.profile.ordered_quadratic_rows (p.full.trans p.rank) deg p.lt
  exact ⟨γ,p,deg,l,τ,h0,sep,move,lt,out,fix⟩

namespace QuadraticRows
variable (r : QuadraticRows C)
local notation "m" => r.p.profile
local notation "ρ" => r.τ.toRingEquiv


def x (i : Fin 5) := (m).x (r.labels i)
def q (i : Fin 5) := (m).q (r.labels i)
def a (i : Fin 5) := (m).a (r.labels i)
def codeg (i : Fin 5) := (r.q i)⁻¹
def χ (i : Fin 5) := J r.γ (r.labels i)

theorem xpos (i) : 0 < r.x i := (m).xpos _
theorem qpos (i) : 0 < r.q i := (m).qpos _
theorem apos (i) : 0 < r.a i := (m).apos _
theorem pos (i) : 0 < r.codeg i := inv_pos.mpr (r.qpos _)
theorem xmem (i) : (r.x i : ℂ) ∈ L := (m).xmem _
theorem qmem (i) : (r.q i : ℂ) ∈ L := (m).qmem _
theorem amem (i) : (r.a i : ℂ) ∈ L := by
  rw [a,MassProfile.a,Complex.ofReal_div]
  exact (L).div_mem (r.xmem _) (r.qmem _)

theorem aint (i) : IsIntegral ℤ (r.a i : ℂ) := (m).aint _
theorem codeg_mem (i) : (r.codeg i : ℂ) ∈ L := by
  rw [codeg,Complex.ofReal_inv]
  exact (L).inv_mem (r.qmem _)

theorem codeg_eq (i) : (r.codeg i : ℂ) = f (r.χ i) := by
  change (((conjugateMass C r.γ (r.labels i))⁻¹ : ℝ) : ℂ) = _
  rw [Complex.ofReal_inv,conjugateMass_eq,inv_inv,signedQuotientCodegree_conjugate]
  rfl

theorem dNumber (i) : IsDNumber (r.codeg i : ℂ) := by
  rw [codeg_eq]
  exact (signedQuotientCodegree_conditions C _).2

theorem a_div (i) : r.a i / r.codeg i = r.x i := by
  rw [codeg,div_inv_eq_mul,mul_comm]
  exact (m).qa _

theorem x0 : r.x 0 = (F)⁻¹ := by
  rw [x,r.unit]
  exact inductionMass_unit C


theorem xaction (i) : r.τ (r.x i : ℂ) = (r.x (π₂ i) : ℂ) := by
  unfold x
  rw [← r.action]
  exact (m).xaction _ _

theorem qaction (i) : r.τ (r.q i : ℂ) = (r.q (π₂ i) : ℂ) := by
  unfold q
  rw [← r.action]
  exact (m).qaction _ _

theorem aaction (i) : r.τ (r.a i : ℂ) = (r.a (π₂ i) : ℂ) := by
  unfold a
  rw [← r.action]
  exact (m).aaction _ _

theorem codeg_action (i) : r.τ (r.codeg i : ℂ) = (r.codeg (π₂ i) : ℂ) := by
  rw [codeg,codeg,Complex.ofReal_inv,map_inv₀,r.qaction,Complex.ofReal_inv]

theorem q01 : r.q 0 ≤ r.q 1 := by
  have h : J r.τ (r.labels 0) = r.labels 1 := r.action 0
  unfold q
  rw [← h,r.unit]
  exact (m).qmin _

theorem degree01 : r.codeg 1 ≤ r.codeg 0 :=
  (inv_le_inv₀ (r.qpos _) (r.qpos _)).mpr r.q01

theorem degree23 : r.codeg 3 < r.codeg 2 :=
  (inv_lt_inv₀ (r.qpos _) (r.qpos _)).mpr r.ordered

theorem x01 : r.x 0 < r.x 1 := by
  have h : r.labels 1 ≠ r.labels 0 := r.labels.injective.ne (by decide)
  rw [r.unit] at h
  rw [x,r.unit]
  exact (m).xmin _ h

theorem pair (z : L) :
    ((Algebra.trace ℚ (L) z:ℚ):ℂ) = (z:ℂ)+ρ z ∧
    ((Algebra.norm ℚ z:ℚ):ℂ) = (z:ℂ)*ρ z := by
  refine quadratic_embedding_pair_of_move (L) r.deg (r.xmem 0) ?_ z
  change r.τ (r.x 0 : ℂ) ≠ _
  rw [r.xaction,Ne,Complex.ofReal_inj]
  exact r.x01.ne'

theorem integral_product {x y : ℝ} (xp : 0 < x) (yp : 0 < y)
    (mem : (x:ℂ) ∈ L) (int : IsIntegral ℤ (x:ℂ))
    (act : r.τ (x:ℂ) = (y:ℂ)) : 1 ≤ x*y := by
  obtain ⟨_,n,_,hn⟩ := quadratic_trace_norm_integers (L) r.pair mem int
  change (n:ℂ) = (x:ℂ) * r.τ (x:ℂ) at hn
  rw [act] at hn
  have val : (n:ℝ) = x*y := by exact_mod_cast hn
  have pos : (0:ℝ) < n := val.symm ▸ (mul_pos xp yp)
  have np : 0 < n := by exact_mod_cast pos
  rw [← val]
  exact_mod_cast np

theorem product : 1 ≤ r.a 0 * r.a 1 :=
  r.integral_product (r.apos 0) (r.apos 1) (r.amem 0) (r.aint 0) (r.aaction 0)

theorem a01 : r.a 0 < r.a 1 := by
  have le := (m).amin (r.labels 1)
  have a0 : r.a 0 < 1 := by rw [a,r.unit]; exact r.p.lt
  have lo : r.a 0 ≤ r.a 1 := by rw [a,r.unit]; exact le
  refine lo.lt_of_ne fun eq => ?_
  have one := r.product
  rw [← eq] at one
  nlinarith only [r.apos 0,one,a0]


theorem radical :
    ∃ k : ℕ, 1 < k ∧ Squarefree k ∧ (Real.sqrt k:ℂ) ∈ L ∧
      r.τ (Real.sqrt k:ℂ) = -(Real.sqrt k:ℂ) := by
  refine exists_squarefree_radical r.pair r.degree23 (r.codeg_mem 2)
    (r.dNumber 2).choose (r.codeg_action 2) ?_
  rintro ⟨t,ht⟩
  have eq : (t:ℂ) = (r.codeg 2:ℂ) := by exact_mod_cast ht
  have act : r.τ (r.codeg 2:ℂ) = (r.codeg 3:ℂ) := r.codeg_action 2
  rw [← eq,map_ratCast,eq,Complex.ofReal_inj] at act
  exact r.degree23.ne' act

theorem qsum : r.q 0 + r.q 1 + r.q 2 + r.q 3 + r.q 4 = 1 := by
  have eq : ∑ i, r.q i = 1 := (r.labels.sum_comp (m).q).trans (m).qsum
  simp [Fin.sum_univ_succ] at eq
  linarith only [eq]

theorem xsum : r.x 0 + r.x 1 + r.x 2 + r.x 3 + r.x 4 = 1 := by
  have eq : ∑ i, r.x i = 1 := (r.labels.sum_comp (m).x).trans (m).xsum
  simp [Fin.sum_univ_succ] at eq
  linarith only [eq]

theorem div_codeg (i) : 1 / r.codeg i = r.q i := by
  rw [codeg,one_div,inv_inv]

theorem x4 : r.q 4 ≤ r.x 4 := (m).mass_of_fixed r.fixed

theorem excess : r.q 0 + r.q 1 < r.x 0 + r.x 1 := by
  have x (i) : r.q i * r.a i = r.x i := (m).qa _
  have h : 2 < r.a 0 + r.a 1 := by
    nlinarith only [r.product,sq_pos_of_ne_zero (sub_ne_zero.mpr r.a01.ne),
      r.apos 0,r.apos 1]
  nlinarith only [mul_pos (add_pos (r.qpos 0) (r.qpos 1)) (sub_pos.mpr h),
    mul_nonneg (sub_nonneg.mpr r.q01) (sub_nonneg.mpr r.a01.le),x 0,x 1]

theorem remaining : r.x 2 + r.x 3 < r.q 2 + r.q 3 := by
  linarith only [r.xsum,r.qsum,r.x4,r.excess]

end QuadraticRows
end CatLib.RankFive
