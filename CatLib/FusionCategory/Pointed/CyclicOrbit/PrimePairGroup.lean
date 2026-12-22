/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:50:44 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.PrimePair
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Sequence
public import CatLib.GroupTheory.ScalarTransfer
public import CatLib.GroupTheory.RootableUnits
public import CatLib.GroupTheory.Dihedral.Cyclic

/-! # Brauer–Picard groups of nonabelian groups of order pq -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeProduct.Frame
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical IsMulCommutative
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {G k : Type} [Group G] [Field k]
local notation "V" => Untwisted k G
local notation "Z" => Center (Untwisted k G)
local notation "h₀" => trivialTwist k G
open FusionCenter DoubleTriple Limits BraidedAutEquivClass
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (D : Frame p q G)
variable [Fintype G] [IsAlgClosed k] [CharZero k]
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) G)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "Sub" => ClosedSimpleClasses k (Center (Untwisted k G))
local notation "N" => trivial_normalized (𝕜 := k) G
local notation "Stab" => MulAction.stabilizer (A) (S₀)
local notation "L" => DoubleTriple.subcategory (trivialTwist k G) (diagonal kˣ D.R)

variable (k)
include D

omit [CharZero k] in
theorem multiplier (lt : p < q) : Subsingleton (ScalarH2 G kˣ) := by
  let := rootableByUnitsOfIsAlgClosed k
  apply ScalarCocycle.coprime_indices D.R D.K
  have r : D.R.index = p := by
    have h := D.R.card_mul_index
    rw [D.cr,D.total] at h
    exact Nat.eq_of_mul_eq_mul_left hq.out.pos h
  have s : D.K.index = q := by
    have h := D.K.index_mul_card
    rw [D.ck,D.total] at h
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos h
  rw [r,s]
  exact (Nat.coprime_primes hp.out hq.out).mpr lt.ne

theorem outside (lt : p < q) (a : A) (h : a ∉ Stab) : a^2 = 1 :=
  reflection D.R (D.multiplier k lt) (D.r 1) D.nonzero D.generates D.inner
    (D.index_two k) (D.realize k) a h

end CatLib.PrimeProduct.Frame

namespace CatLib.PrimeProduct
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {G : Type} [Group G] [Fintype G] (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (lt : p < q) (card : Nat.card G = p*q) (nonab : ¬ IsMulCommutative G)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "Stab" => MulAction.stabilizer (A) (Subtype.val (canonicalCopy (𝕜 := k) G))
include lt card nonab

/-- Lemma 10.1 with no choice of a presentation. -/
theorem outer : Nonempty (Multiplicative (ZMod ((q-1)/p)) ≃* OuterAut G) :=
  ⟨(Classical.choice (exists_frame lt card nonab)).outerCyclic⟩

theorem orbit_size : Nat.card (representationOrbit (𝕜 := k) G) = 2 :=
  (canonicalCopy (𝕜 := k) G).property.stabilizer_index.symm.trans
    ((Classical.choice (exists_frame lt card nonab)).index_two k)

/-- Lemma 10.2 via the double braiding. -/
theorem involution (a : A) (h : a ∉ Stab) : orderOf a = 2 := by
  obtain ⟨D⟩ := exists_frame lt card nonab
  have e := D.outside k lt a h
  exact (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one e) |>.resolve_left
    (fun t => h ((orderOf_eq_one_iff.mp t).symm ▸ (Stab).one_mem))

/-- Equation (44), using the convention that DihedralGroup m has order 2m. -/
theorem dihedral : Nonempty (DihedralGroup ((q-1)/p) ≃* (A)) := by
  obtain ⟨D⟩ := exists_frame lt card nonab
  let : NeZero ((q-1)/p) := ⟨(Nat.div_pos (by omega) hp.out.pos).ne'⟩
  obtain ⟨f⟩ := Dihedral.cyclic (n := (q-1)/p)
  obtain ⟨e⟩ := GeneralizedDihedral.exists_iso (D.index_two k)
    (D.outerCyclic.trans (outerStabilizer k (D.multiplier k lt))) (D.outside k lt)
  exact ⟨f.symm.trans e⟩

end CatLib.PrimeProduct