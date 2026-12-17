/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:24:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActiveCount
public import CatLib.FusionCategory.Frobenius.SummandModel
public import CatLib.FusionCategory.Frobenius.QuasiDeterminant
public import CatLib.FusionCategory.Frobenius.RigidTriple

/-! # Reduction of rigid integrality to active configurations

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

theorem integralModel_two_quasi (small : n ≤ 2) (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) : IntegralModel ρ := by
  have classify (g : stabilizer w) (hg : g ∈ intervalGenerators w) :
      g = 1 ∨ g.val = twist (strand n) 0 2 := by
    obtain ⟨i,_|(_|l),h,e⟩ := hg
    · exact .inl (Subtype.ext e.symm)
    · rw [twist_one] at e
      exact .inl (Subtype.ext e.symm)
    right
    rw [show i = 0 by omega,show l = 0 by omega] at e
    exact e.symm
  apply (integralModel_iff_interval_traces ρ irr q).mpr
  intro l _ _ gen
  apply QuasiUnipotent.trace
  clear * - l classify gen q
  induction l with
  | nil =>
    rw [List.prod_nil]
    exact ⟨1,one_pos,by rw [pow_one,map_one,sub_self]; exact ⟨1,pow_one _⟩⟩
  | cons g l ih =>
    have hg := gen g (List.mem_cons_self ..)
    have rest := fun x hx => gen x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons]
    apply (q _ (intervalGenerators_twist w hg)).mul (ih rest)
    apply Commute.list_prod_right
    intro x hx
    rcases classify g hg with e|e
    · rw [e]; exact Commute.one_left _
    rcases classify x (rest x hx) with f|f
    · rw [f]; exact Commute.one_right _
    rw [show g = x from Subtype.ext (e.trans f.symm)]
    exact Commute.refl _

namespace Profile

/-- The optional periodicity condition is inherited by every summand.
A rank cutoff allows the same reduction to prove bounded-rank results. -/
def ActiveCase (I : Type*) (P : Prop) (d b : ℕ) : Prop :=
  ∀ {m : ℕ}, 4 ≤ m → m ≤ b → ∀ u : Fin m → I,
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (stabilizer u) W), 3 ≤ finrank ℂ W → finrank ℂ W ≤ d →
    Active σ m → σ.IsIrreducible → (Set.range fun g => LinearMap.det (σ g)).Finite →
    (∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g) →
    (P → ∀ g ∈ twists (stabilizer u), Periodic σ g) →
    Parabolic (twists (stabilizer u)) (Rep.of (σ.linHom σ)) →
    ¬ FiniteLineOrbit σ → IntegralModel σ

private structure Failure (P : Prop) (d : ℕ) (ρ : Representation ℂ (stabilizer w) V) : Prop where
  bound : finrank ℂ V ≤ d
  irr : ρ.IsIrreducible
  q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g
  per : P → ∀ g ∈ twists (stabilizer w), Periodic ρ g
  rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))
  bad : ¬ IntegralModel ρ

variable {ρ} {P : Prop} {d b : ℕ}

private theorem Failure.large (f : Failure P d ρ) : 3 ≤ finrank ℂ V := by
  by_contra! h
  exact f.bad (integralModel_rank_three_reflections ρ f.irr f.q
    (intervalReflections_of_small ρ (by omega) f.q) (by omega))

private theorem Failure.swap (f : Failure P d ρ) (i : ℕ) :
    Failure P d (Forget.permuted ρ (strand n i)) := by
  let t := strand n i
  let r := Forget.reorderSplit w t
  have sc : ∀ g, r.p g = 1 → Scalar (ρ g) := by
    intro g hg
    have e : g = 1 := Forget.undo_injective w t (hg.trans (map_one _).symm)
    exact ⟨1,by rw [e,map_one,one_smul]⟩
  have l := f.large
  refine ⟨f.bound,StrandDescent.descend_simple r ρ sc f.irr,?_,?_,
    StrandDescent.descend_rigid r ρ sc f.rig,
    fun m => f.bad (StrandDescent.ascend r ρ sc f.irr f.q m (by omega))⟩
  · intro g hg
    obtain ⟨m,hm,e⟩ := f.q (r.s g) (Forget.reordered_disk t g hg)
    refine ⟨m,hm,?_⟩
    change IsNilpotent (ρ (r.s (g^m)) - 1)
    rw [map_pow]; exact e
  intro p g hg
  obtain ⟨m,hm,e⟩ := f.per p (r.s g) (Forget.reordered_disk t g hg)
  refine ⟨m,hm,?_⟩
  change ρ (r.s (g^m)) = 1
  rw [map_pow]; exact e

private def Example (P : Prop) (d b : ℕ) (I : Type*) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (n k : ℕ) :=
  ∃ (w : Fin n → I) (ρ : Representation ℂ (stabilizer w) V), Failure P d ρ ∧ Tail ρ k ∧ (support ρ).card ≤ b

private theorem shorter (h : k ≤ n) (i : ℕ) (lt : i < k)
    {w : Fin n → I} {ρ : Representation ℂ (stabilizer w) V} (f : Failure P d ρ)
    (tail : Tail ρ k) (bound : (support ρ).card ≤ b) (idle : Idle ρ i) : Example P d b I V n (k-1) := by
  rcases (show i+1 ≤ k from lt).eq_or_lt with e|l
  · refine ⟨w,ρ,f,fun j hj jn => ?_,bound⟩
    by_cases a : j = i
    · exact a.symm ▸ idle
    exact tail j (by omega) jn
  have hi : i+1 < n := by omega
  exact shorter h (i+1) l (f.swap i) (keep_tail hi idle l tail)
    ((support_swap ρ hi idle).trans bound) (shift hi idle)
termination_by k-i

private theorem arrange (a : Example P d b I V n n) :
    ∃ (k : ℕ) (_ : k ≤ n) (u : Fin n → I) (σ : Representation ℂ (stabilizer u) V),
      Failure P d σ ∧ Tail σ k ∧ Active σ k ∧ k ≤ b := by
  have ex : ∃ k, Example P d b I V n k := ⟨n,a⟩
  let k := Nat.find ex
  have h : k ≤ n := Nat.find_min' ex a
  obtain ⟨u,σ,f,tail,bound⟩ := (show Example P d b I V n k from Nat.find_spec ex)
  have active : Active σ k := fun i hi idle =>
    Nat.find_min ex (show k-1 < k by omega) (shorter h i hi f tail bound idle)
  exact ⟨k,h,u,σ,f,tail,active,(le_support σ h active).trans bound⟩

private theorem impossible (test : ActiveCase I P d b) (n : ℕ) : ¬ Example P d b I V n n := by
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    intro a
    obtain ⟨k,h,u,σ,f,tail,active,kb⟩ := arrange a
    apply f.bad
    have dim := f.large
    rcases h.eq_or_lt with e|lt
    · subst k
      by_cases small : n ≤ 2
      · exact integralModel_two_quasi σ small f.irr f.q
      by_cases t : n = 3
      · subst n
        exact integralModel_three_quasi σ f.irr f.q f.rig
      apply test (by omega) kb u σ dim f.bound active f.irr (quasi_finite_determinant σ f.q)
        f.q f.per f.rig
      let := stabilizer_fg u
      exact fun line => f.bad (integralModel_of_finite_line σ f.irr f.q f.rig line)
    apply model_of_atoms h σ tail active f.irr f.q (by omega)
    intro U aU
    by_contra bad
    apply ih k lt (V := U.toSubmodule)
    refine ⟨_,U.toRepresentation,⟨U.toSubmodule.finrank_le.trans f.bound,
      Constituent.irreducible_of_atom aU,?_,?_,rigid_atom h σ tail active f.irr f.rig U aU,
      bad⟩,fun _ _ _ => by omega,(support_le _).trans kb⟩
    · exact fun g hg => quasi_subrepresentation U (restrict_quasi σ h f.q g hg)
    intro p g hg
    apply periodic_subrepresentation
    obtain ⟨m,hm,e⟩ := f.per p (sectionMap h u g) (put_disk h (show DiskTwist g.val from hg))
    refine ⟨m,hm,?_⟩
    change σ (sectionMap h u (g^m)) = 1
    rw [map_pow]; exact e

theorem integralModel_of_active (test : ActiveCase I P d b) (size : (support ρ).card ≤ b)
    (bound : finrank ℂ V ≤ d)
    (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (per : P → ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) : IntegralModel ρ := by
  by_contra bad
  exact impossible test n (V := V) ⟨w,ρ,⟨bound,irr,q,per,rig,bad⟩,fun _ _ _ => by omega,size⟩

end Profile

/-- At most three ordinary strands have nontrivial projective motion.
No constraint on rank, coloring or total number of strands is necessary. -/
theorem integralModel_three_active (small : (Profile.support ρ).card ≤ 3)
    (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) : IntegralModel ρ := by
  apply Profile.integralModel_of_active (P := False) _ small le_rfl irr q (fun f => f.elim) rig
  intro m lo hi
  omega

end CatLib.Frobenius.External
