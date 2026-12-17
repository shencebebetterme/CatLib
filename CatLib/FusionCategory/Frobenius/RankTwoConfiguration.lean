/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:31:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteExtensionSpan
public import CatLib.FusionCategory.Frobenius.IntervalGeneration
public import CatLib.FusionCategory.Frobenius.IntegralDescent
public import CatLib.FusionCategory.Frobenius.CyclicPeripheral

/-! # Rank-two integrality on colored configurations

Two interval twists either commute or have a product conjugate to
one covered by the overlap identity. Thus quasi-unipotence on disk twists
suffices for a stable spanning group in rank two, in every degree.
No rigidity, irreducibility or determinant assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open ArtinBraid BraidPadding Sphere ColoredBraid Constituent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Disk
open Intervals
variable {n : ℕ}

theorem interval_pair {i l j m : ℕ} (hi : i+l ≤ n) (hj : j+m ≤ n) :
    TwistProduct (twist (strand n) i l * twist (strand n) j m) := by
  have step {a b c d : ℕ} (h : a+b ≤ n) (k : c+d ≤ n) (ac : a ≤ c) :
      TwistProduct (twist (strand n) a b * twist (strand n) c d) := by
    have A := TwistProduct.disk (interval_twist n a b h)
    have B := TwistProduct.disk (interval_twist n c d k)
    by_cases e : a+b ≤ c
    · exact .mul A B (Intervals.disjoint (strand_artin n) a b c d k e)
    by_cases f : c+d ≤ a+b
    · exact .mul A B (nested (strand_artin n) a b c d h ac f)
    have t := overlap (strand_artin n) (TwistProduct.closed n)
      (fun x y xy => .disk (interval_twist n x y xy)) a (c-a) (a+b-c) (c+d-(a+b)) (by omega)
    rwa [show c-a+(a+b-c) = b by omega,show a+(c-a) = c by omega,
      show a+b-c+(c+d-(a+b)) = d by omega] at t
  rcases le_total i j with h|h
  · exact step hi hj h
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using
    (step hj hi h).conjugate (twist (strand n) i l)

end Disk

namespace External
open Disk Disk.Intervals
variable {I : Type*} {n : ℕ} (w : Fin n → I)

def intervalGenerators : Set (stabilizer w) :=
  {g | ∃ i l : ℕ, i+l ≤ n ∧ twist (strand n) i l = g.val}

theorem intervalGenerators_finite : (intervalGenerators w).Finite := by
  let f (a : Fin (n+1) × Fin (n+1)) := twist (strand n) a.1 a.2
  have fin : ((stabilizer w).subtype ⁻¹' Set.range f).Finite :=
    (Set.finite_range f).preimage (Subgroup.subtype_injective _).injOn
  apply fin.subset
  rintro g ⟨i,l,h,e⟩
  exact ⟨(⟨i,by omega⟩,⟨l,by omega⟩),e⟩

theorem intervalGenerators_twist {g : stabilizer w} (h : g ∈ intervalGenerators w) :
    g ∈ twists (stabilizer w) := by
  obtain ⟨i,l,hl,e⟩ := h
  change DiskTwist g.val
  rw [← e]
  exact interval_twist n i l hl

theorem intervalGenerators_pair {g k : stabilizer w} (hg : g ∈ intervalGenerators w)
    (hk : k ∈ intervalGenerators w) : TwistProduct (g*k).val := by
  obtain ⟨i,l,h,e⟩ := hg
  obtain ⟨j,m,b,f⟩ := hk
  rw [Subgroup.coe_mul,← e,← f]
  exact interval_pair h b

theorem intervalGenerators_kernel :
    ((endpointPerm n).comp (stabilizer w).subtype).ker = Subgroup.closure (intervalGenerators w) := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr fun g hg =>
    (show DiskTwist g.val from intervalGenerators_twist w hg).pure)
  have le : (endpointPerm n).ker ≤ (Subgroup.closure (intervalGenerators w)).map (stabilizer w).subtype := by
    rw [pure_intervals]
    apply (Subgroup.closure_le _).mpr
    rintro _ (h|⟨i,l,_,hl,rfl⟩)
    · exact h.elim
    exact ⟨(TwistProduct.disk (interval_twist n i l hl)).colored w,
      Subgroup.subset_closure ⟨i,l,hl,rfl⟩,rfl⟩
  intro g hg
  obtain ⟨x,hx,e⟩ := le (show g.val ∈ (endpointPerm n).ker from hg)
  exact (Subtype.ext e : x = g) ▸ hx

theorem stableSpan_rank_two_quasi {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V) (d : Module.finrank ℂ V = 2)
    (period : ∀ b ∈ twists (stabilizer w), QuasiUnipotent ρ b) : StableSpan ρ := by
  refine stableSpan_of_quasi_pairs ρ d _ (intervalGenerators_finite w)
    (intervalGenerators_kernel w).le (fun g h => period g (intervalGenerators_twist w h)) ?_
  exact fun _ hg _ hk => quasi_product period (intervalGenerators_pair w hg hk)

theorem stableSpan_rank_two {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V) (d : Module.finrank ℂ V = 2)
    (p : ∀ b ∈ twists (stabilizer w), Periodic ρ b) : StableSpan ρ :=
  stableSpan_rank_two_quasi w ρ d (fun b hb => (p b hb).quasiUnipotent)

theorem integralModel_rank_two {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V) (d : Module.finrank ℂ V = 2)
    (irr : ρ.IsIrreducible) (p : ∀ b ∈ twists (stabilizer w), QuasiUnipotent ρ b) :
    IntegralModel ρ :=
  integralModel_of_stableSpan irr (stableSpan_rank_two_quasi w ρ d p)

/-- The original arithmetic statement restricted to ranks at least three. -/
def RigidFromRankThree {G : Type} [Group G] (X : Compactification G) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), 3 ≤ Module.finrank ℂ V → ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ L ∈ X.neighborhoods, ∀ g ∈ L, QuasiUnipotent ρ g) →
    X.middle (Rep.of (traceZero ρ).toRepresentation) = ⊥ → IntegralModel ρ

theorem rigid_iff_rank_three (X : Compactification (stabilizer w))
    (per : Peripheral w X.neighborhoods) : RigidIntegrality X ↔ RigidFromRankThree X := by
  rw [rigidIntegrality_iff]
  constructor
  · intro h V _ _ _ ρ d
    exact h ρ (by omega)
  intro h V _ _ _ ρ d irr det q z
  rcases le_or_gt 3 (Module.finrank ℂ V) with hi|lo
  · exact h ρ hi irr det q z
  apply integralModel_rank_two w ρ (by omega) irr
  intro b hb
  obtain ⟨L,hL,mem⟩ := per.transverse b hb
  exact q L hL b mem

theorem esnaultGroechenig_iff_rank_three : EsnaultGroechenig ↔
    ∀ {J : Type 1} {m : ℕ}, 3 ≤ m → ∀ u : Fin m → J,
      ∃ X : Compactification (stabilizer u), Peripheral u X.neighborhoods ∧ RigidFromRankThree X := by
  rw [esnaultGroechenig_iff]
  refine forall_congr' fun J => forall_congr' fun m => forall_congr' fun _ =>
    forall_congr' fun u => exists_congr fun X => and_congr_right fun per => ?_
  exact (rigidIntegrality_iff X).symm.trans (rigid_iff_rank_three u X per)

end External

namespace Sphere
open External

/-- The residual arithmetic statement for the proof of Theorem 1.1. -/
def ConfigurationFromRankThree : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 3 ≤ n → ∀ (w : Fin n → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 3 ≤ Module.finrank ℂ V → ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ g ∈ twists (stabilizer w), Periodic ρ g) →
    Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)) → StableSpan ρ

theorem configuration_iff_rank_three : ConfigurationIntegrality ↔ ConfigurationFromRankThree := by
  constructor
  · intro h I n _ w V _ _ _ ρ _
    exact h w ρ
  intro h I n w V _ _ _ ρ irr det period par
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (stabilizer w)) ρ.asModule
  have pos : 0 < Module.finrank ℂ V := Module.finrank_pos
  by_cases one : Module.finrank ℂ V = 1
  · exact (integralModel_rank_one ρ one det).stableSpan
  by_cases two : Module.finrank ℂ V = 2
  · exact stableSpan_rank_two w ρ two period
  have hn : 3 ≤ n := by
    by_contra! lo
    let := stabilizer_commutative w (by omega)
    exact one (Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ)
  exact h hn w ρ (by omega) irr det period par

end Sphere
end CatLib.Frobenius
