/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:55:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RankOneModel

/-! # Cyclic peripheral data and the integrality input on at most two strands

The peripheral conditions in the monodromy formulation can be realized by
the cyclic subgroups of the disk twists. For these subgroups the local kernel
is exactly the space of parabolic classes. We use this algebraic model to
discharge the full configuration input when the braid group is abelian.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid ColoredBraid Sphere Disk Boundary groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {I : Type*} {n : ℕ} (w : Fin n → I)

def cyclicTwists : Set (Subgroup (stabilizer w)) :=
  Subgroup.zpowers '' twists (stabilizer w)

private theorem twist_zpow {g : GroupOn n} (h : TwistProduct g) (z : ℤ) :
    TwistProduct (g ^ z) := by
  have p (k : ℕ) : TwistProduct (g ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero,← mul_inv_cancel g]
      exact .mul h (.inv h) (Commute.refl g).inv_right
    | succ k ih =>
      rw [pow_succ]
      exact .mul ih h ((Commute.refl g).pow_left k)
  cases z with
  | ofNat k => rw [Int.ofNat_eq_natCast,zpow_natCast]; exact p _
  | negSucc k => rw [zpow_negSucc]; exact .inv (p _)

theorem cyclicTwists_peripheral : Peripheral w (cyclicTwists w) := by
  constructor
  · rintro _ ⟨b,hb,rfl⟩ x hx
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨1,by decide,Or.inr ?_⟩
    rw [pow_one,Subgroup.coe_zpow]
    exact twist_zpow (.disk hb) k
  · exact fun b hb => ⟨_,⟨b,hb,rfl⟩,Subgroup.mem_zpowers b⟩

/-- This is an algebraic witness for the degree-one data. It does not
assert a geometric identification with a particular compactification. -/
def twistData : Compactification (stabilizer w) where
  neighborhoods := cyclicTwists w
  middle A := localKernel A (cyclicTwists w)
  leray _ _ _ := le_rfl

theorem twistData_iff (A : Rep.{0} ℂ (stabilizer w)) [FiniteDimensional ℂ A] :
    (twistData w).middle A = ⊥ ↔ Parabolic (twists (stabilizer w)) A := by
  refine ⟨?_,(cyclicTwists_peripheral w).rigid⟩
  intro h b hb
  have mem : H1π A b ∈ (twistData w).middle A := by
    apply (Submodule.mem_iInf _).mpr
    intro L
    apply (Submodule.mem_iInf _).mpr
    rintro ⟨g,hg,rfl⟩
    rw [LinearMap.mem_ker,restrictH1_apply]
    obtain ⟨x,hx⟩ := hb g hg
    have le : Subgroup.zpowers g ≤ fixesNegative b x := Subgroup.zpowers_le.mpr hx.symm
    exact (trivialAlong_iff b _).mp ⟨x,fun y => le y.property⟩
  rw [h] at mem
  exact (Submodule.mem_bot ℂ).mp mem

theorem stabilizer_commutative (hn : n ≤ 2) : IsMulCommutative (stabilizer w) := by
  have pair : (Set.range (generator n)).Pairwise Commute := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    rw [show i = j by omega]
  have com := Subgroup.isMulCommutative_closure pair
  rw [generator,PresentedGroup.closure_range_of] at com
  exact ⟨⟨fun x y => Subtype.ext (setLike_mul_comm (Subgroup.mem_top x.val)
    (Subgroup.mem_top y.val))⟩⟩

theorem esnaultGroechenig_small (hn : n ≤ 2) :
    ∃ X : Compactification (stabilizer w), Peripheral w X.neighborhoods ∧ RigidIntegrality X := by
  let := stabilizer_commutative w hn
  exact ⟨twistData w,cyclicTwists_peripheral w,rigidIntegrality_commutative _⟩

/-- Restrict the arithmetic test to irreducible systems of rank at least two. -/
def HigherRankIntegrality {G : Type} [Group G] (X : Compactification G) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), 2 ≤ Module.finrank ℂ V → ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ L ∈ X.neighborhoods, ∀ g ∈ L, QuasiUnipotent ρ g) →
    X.middle (Rep.of (traceZero ρ).toRepresentation) = ⊥ → IntegralModel ρ

theorem rigidIntegrality_iff {G : Type} [Group G] (X : Compactification G) :
    RigidIntegrality X ↔ HigherRankIntegrality X := by
  constructor
  · intro h V _ _ _ ρ _ irr
    exact h ρ irr
  intro h V _ _ _ ρ irr det q z
  rcases le_or_gt 2 (Module.finrank ℂ V) with d|d
  · exact h ρ d irr det q z
  · have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
    have pos : 0 < Module.finrank ℂ V := Module.finrank_pos
    exact integralModel_rank_one ρ (by omega) det

theorem esnaultGroechenig_iff : EsnaultGroechenig ↔
    ∀ {I : Type 1} {n : ℕ}, 3 ≤ n → ∀ w : Fin n → I,
      ∃ X : Compactification (stabilizer w), Peripheral w X.neighborhoods ∧ HigherRankIntegrality X := by
  constructor
  · intro h I n _ w
    obtain ⟨X,per,int⟩ := h w
    exact ⟨X,per,(rigidIntegrality_iff X).mp int⟩
  intro h I n w
  rcases le_or_gt 3 n with hn|hn
  · obtain ⟨X,per,int⟩ := h hn w
    exact ⟨X,per,(rigidIntegrality_iff X).mpr int⟩
  · exact esnaultGroechenig_small w (by omega)

end CatLib.Frobenius.External
