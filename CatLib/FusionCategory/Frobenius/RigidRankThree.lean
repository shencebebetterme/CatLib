module

public import CatLib.FusionCategory.Frobenius.ProfileExchange
public import CatLib.FusionCategory.Frobenius.OutsideMark
public import CatLib.FusionCategory.Frobenius.RigidFour
public import CatLib.FusionCategory.Frobenius.RigidTriple
public import Mathlib.GroupTheory.Schreier

/-! # Rigid integrality in rank three for every configuration

Minimize the number of strands and then the length of a prefix
outside which all strands are inactive. Moving any remaining inactive
strand to the end of that prefix contradicts minimality. The prefix
is therefore preserved by the color stabilizer, and rigidity descends
to the corresponding smaller configuration.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals Disk.Mask
  RankOneUpdate OrderedCover
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I : Type*} {n k : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

theorem stabilizer_fg (w : Fin n → I) : Group.FG (stabilizer w) := by
  have : Group.FG (GroupOn n) := Group.fg_iff.mpr
    ⟨Set.range (generator n),by rw [generator,PresentedGroup.closure_range_of],Set.finite_range _⟩
  have : (stabilizer w).FiniteIndex := Subgroup.finiteIndex_of_le (pure_le_stabilizer w)
  infer_instance

namespace Profile

private structure Failure (ρ : Representation ℂ (stabilizer w) V) : Prop where
  irr : ρ.IsIrreducible
  q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g
  rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))
  bad : ¬ IntegralModel ρ

variable {ρ} (dim : finrank ℂ V = 3)

private theorem Failure.infinite (f : Failure ρ) : ¬ FiniteLineOrbit ρ := by
  let := stabilizer_fg w
  exact fun a => f.bad (integralModel_of_finite_line ρ f.irr f.q f.rig a)

include dim in
private theorem Failure.simple (f : Failure ρ) : (ordered ρ).IsIrreducible := by
  by_contra e
  exact f.bad (integralModel_of_reducible ρ f.irr f.q e (.inl (by omega)))

include dim in
private theorem Failure.descend (f : Failure ρ) {u : Fin k → I} (r : StrandDescent.Split w u)
    (lift : ∀ g : stabilizer u, DiskTwist g.val → DiskTwist (r.s g).val)
    (sc : ∀ g, r.p g = 1 → Scalar (ρ g)) : Failure (StrandDescent.via r ρ) where
  irr := StrandDescent.descend_simple r ρ sc f.irr
  rig := StrandDescent.descend_rigid r ρ sc f.rig
  bad model := f.bad (StrandDescent.ascend r ρ sc f.irr f.q model (by omega))
  q g hg := by
    obtain ⟨m,hm,t⟩ := f.q _ (lift g hg)
    refine ⟨m,hm,?_⟩
    change IsNilpotent (ρ (r.s (g^m)) - 1)
    rw [map_pow]
    exact t

include dim in
private theorem Failure.swap (f : Failure ρ) (i : ℕ) : Failure (Forget.permuted ρ (strand n i)) := by
  apply f.descend dim (Forget.reorderSplit w (strand n i)) (Forget.reordered_disk _)
  intro g hg
  have e : g = 1 := Forget.undo_injective w (strand n i) (hg.trans (map_one _).symm)
  exact ⟨1,by rw [e,map_one,one_smul]⟩

private def Example (I : Type*) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (n k : ℕ) :=
  ∃ (w : Fin n → I) (ρ : Representation ℂ (stabilizer w) V), Failure ρ ∧ Tail ρ k

include dim in
private theorem shorter (h : k ≤ n) (i : ℕ) (lt : i < k)
    {w : Fin n → I} {ρ : Representation ℂ (stabilizer w) V} (f : Failure ρ)
    (tail : Tail ρ k) (idle : Idle ρ i) : Example I V n (k-1) := by
  rcases (show i+1 ≤ k from lt).eq_or_lt with e|l
  · refine ⟨w,ρ,f,fun j hj jn => ?_⟩
    by_cases a : j = i
    · exact a.symm ▸ idle
    exact tail j (by omega) jn
  have hi : i+1 < n := by omega
  exact shorter h (i+1) l (f.swap dim i) (keep_tail hi idle l tail) (shift hi idle)
termination_by k-i

include dim in
private theorem arrange (a : Example I V n n) :
    ∃ (k : ℕ) (_ : k ≤ n) (u : Fin n → I) (σ : Representation ℂ (stabilizer u) V),
      Failure σ ∧ Tail σ k ∧ Active σ k := by
  have ex : ∃ k, Example I V n k := ⟨n,a⟩
  let k := Nat.find ex
  have h : k ≤ n := Nat.find_min' ex a
  obtain ⟨u,σ,f,tail⟩ := (show Example I V n k from Nat.find_spec ex)
  refine ⟨k,h,u,σ,f,tail,?_⟩
  intro i hi idle
  exact Nat.find_min ex (show k-1 < k by omega) (shorter dim h i hi f tail idle)

include dim in
private theorem impossible (n : ℕ) : ¬ Example I V n n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a
    obtain ⟨k,h,u,σ,f,tail,active⟩ := arrange dim a
    rcases h.eq_or_lt with e|lt
    · subst k
      apply f.bad
      by_cases small : n ≤ 2
      · apply integralModel_rank_three_reflections σ f.irr f.q _ dim.le
        apply reflections_of_no_regular σ (f.simple dim) f.q dim
        intro i j p
        unfold Chords.Proper at p
        omega
      by_cases t : n = 3
      · subst n
        exact integralModel_three_quasi σ f.irr f.q f.rig
      by_cases b : n = 4
      · subst n
        exact integralModel_four_rank_three σ f.irr f.q f.rig dim
      obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
      exact integralModel_active_strands σ f.irr f.q dim (by omega) f.infinite active
    have ker := kernel h σ tail active (f.simple dim) (dim.symm ▸ Nat.prime_three) f.infinite
    have smaller := f.descend dim (split h u (preserved h σ tail active))
      (fun _ hg => put_disk h hg) ker
    exact ih k lt ⟨_,_,smaller,fun _ _ _ => by omega⟩

end Profile

/-- Rigid integrality in rank three for any strand count and coloring.
The disk twists may be quasi-unipotent. No determinant hypothesis is needed. -/
theorem integralModel_rank_three (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)))
    (dim : finrank ℂ V = 3) : IntegralModel ρ := by
  by_contra bad
  exact Profile.impossible (I := I) dim n ⟨w,ρ,⟨irr,q,rig,bad⟩,fun _ _ _ => by omega⟩

theorem integralModel_through_three (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)))
    (dim : finrank ℂ V ≤ 3) : IntegralModel ρ := by
  rcases dim.eq_or_lt with e|e
  · exact integralModel_rank_three ρ irr q rig e
  exact integralModel_rank_three_reflections ρ irr q
    (intervalReflections_of_small ρ (by omega) q) dim

/-- The cyclic peripheral data satisfy the rigid-integrality conclusion
in ranks at most three on every configuration. -/
theorem rigidIntegrality_through_three (dim : finrank ℂ V ≤ 3) (irr : ρ.IsIrreducible)
    (localQuasi : ∀ L ∈ (twistData w).neighborhoods, ∀ g ∈ L, QuasiUnipotent ρ g)
    (van : (twistData w).middle (Rep.of (traceZero ρ).toRepresentation) = ⊥) :
    IntegralModel ρ := by
  apply integralModel_through_three ρ irr _ _ dim
  · intro g hg
    obtain ⟨L,hL,m⟩ := (cyclicTwists_peripheral w).transverse g hg
    exact localQuasi L hL g m
  exact (parabolic_iff_traceZero ρ).mpr ((twistData_iff w _).mp van)

end CatLib.Frobenius.External
