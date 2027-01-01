/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:23:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.RelativeLifting

/-! # Keeping markings in a comparison on every open subgroup
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Images
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G B : Type} [Group G] [Group B] [TopologicalSpace B] {p : ℕ}

/-- Only functoriality down the finite quotients is required of a marking. -/
structure FiniteTests (G B : Type) [Group G] [Group B] [TopologicalSpace B] where
  good : ∀ N : OpenNormalSubgroup B, (G →* Part N) → Prop
  mono : ∀ {U N} (h : U ≤ N) (a : G →* Part U), good U a →
    good N ((QuotientGroup.map U.toSubgroup N.toSubgroup (MonoidHom.id B) h).comp a)

namespace FiniteTests
variable (T : FiniteTests G B)

def markings (N : OpenNormalSubgroup B) : Set (completion G → B) :=
  {f | ∃ a : G →* Part N, T.good N a ∧ ∀ x, project N (f (incl G x)) = a x}

theorem markings_mono {U N : OpenNormalSubgroup B} (h : U ≤ N) :
    T.markings U ⊆ T.markings N := by
  rintro f ⟨a,g,e⟩
  refine ⟨_,T.mono h a g,fun x => ?_⟩
  rw [MonoidHom.comp_apply,← e]
  rfl

variable [Group.FG G] [IsTopologicalGroup B] [CompactSpace B]

theorem closed_markings (N : OpenNormalSubgroup B) :
    IsClosed (T.markings N) := by
  have : Finite (G →* Part N) := hom_finite _ _
  have e : T.markings N = ⋃ a ∈ {a | T.good N a},
      ⋂ x, {f : completion G → B | project N (f (incl G x)) = a x} := by
    ext
    simp [markings]
  rw [e]
  refine (Set.toFinite _).isClosed_biUnion fun a _ => isClosed_iInter fun x => ?_
  exact isClosed_eq ((QuotientGroup.continuous_mk (N := N.toSubgroup)).comp
    (continuous_apply (incl G x))) continuous_const

variable [TotallyDisconnectedSpace B] [T2Space B]

theorem of_levels (hp : p.Prime)
    (h : ∀ N m, ∃ a : G →* Part N, (T.good N a ∧ Surjective a) ∧ GivesThrough p B m a) :
    ∃ s : completion G →* B, Continuous s ∧ Surjective s ∧ OnCovers p s ∧
      ∀ N, T.good N ((project N).comp (s.comp (incl G))) := by
  have ne (N) : (solutions p (completion G) N ∩ T.markings N).Nonempty := by
    obtain ⟨a,⟨g,s⟩,b⟩ := GivesThrough.limit (fun a => T.good N a ∧ Surjective a) (h N)
    obtain ⟨v,u,l,e⟩ := GivesThrough.extend hp s b
    choose f hf using fun x => projects N (v x)
    exact ⟨f,⟨v,u,l,hf⟩,a,g,fun x => (hf _).trans (e x)⟩
  obtain ⟨s,c,u,o,t⟩ := covers_with_markings (incl_dense G) hp T.markings T.closed_markings
    T.markings_mono ne
  refine ⟨s,c,u,o,fun N => ?_⟩
  obtain ⟨a,g,e⟩ := t N
  rwa [show (project N).comp (s.comp (incl G)) = a from MonoidHom.ext e]

end FiniteTests


theorem Extends.pull {U Q : Type} [Group U] [Group Q] [TopologicalSpace U]
    {S : Set G} {a : G →* Q} {m : ℕ}
    (h : Extends p U S m a) {j : B →* U} (c : Continuous j) (s : Surjective j) :
    Extends p B S m a := by
  intro D _ _ f o k rel
  obtain ⟨g,op,u⟩ := h D f o k rel
  exact ⟨g.comp j,op.preimage c,u.comp s⟩

variable [Group.FG G] [IsTopologicalGroup B] [CompactSpace B]
  [TotallyDisconnectedSpace B] [T2Space B]

/-- A cofinal set of prime-to-p exponents solves all relative problems. The comparison is
defined on the full profinite completion, with no fixed order imposed on the twists. -/
theorem FiniteTests.of_powers (T : FiniteTests G B) (hp : p.Prime) (S : Set G)
    (h : ∀ N, ∃ r : ℕ, 0 < r ∧ ¬p ∣ r ∧ ∀ m : ℕ, 0 < m → r ∣ m → ¬p ∣ m →
      ∃ a : G →* Part N, T.good N a ∧ Surjective a ∧
        (∀ x ∈ S, a x ^ m = 1) ∧ Extends p B S m a) :
    ∃ s : completion G →* B, Continuous s ∧ Surjective s ∧ OnCovers p s ∧
      ∀ N, T.good N ((project N).comp (s.comp (incl G))) := by
  apply T.of_levels hp
  intro N b
  obtain ⟨r,hr,u,t⟩ := h N
  obtain ⟨l,hl,v,f⟩ := away_exponent hp b
  have away : ¬p ∣ r*l := fun d => (hp.dvd_mul.mp d).elim u v
  obtain ⟨a,g,s,k,e⟩ := t _ (Nat.mul_pos hr hl) (dvd_mul_right _ _) away
  exact ⟨a,⟨g,s⟩,e.bounded hp away (fun d hd le u => dvd_mul_of_dvd_right
    (f d hd le u) r) k continuous_id (surjective_id (α := B)) (j := MonoidHom.id B)⟩

end CatLib.Frobenius.External.Companion.Specialization.Images
