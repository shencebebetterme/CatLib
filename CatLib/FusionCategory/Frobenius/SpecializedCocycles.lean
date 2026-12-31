/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:51:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedActions

/-! # Specializing the entire family of values of a cocycle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {I J G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [Group G] {ρ : Representation ℂ G V}
open groupCohomology

/-- Keep the action and the vector values over the same coefficient field. -/
def NumberCocycle (b : cocycles₁ (Rep.of ρ)) : Prop :=
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
    (∀ g i j, entry i j (ρ g) ∈ K) ∧ ∀ g i, coord i (b g : V) ∈ K

theorem NumberCocycle.linear {b : cocycles₁ (Rep.of ρ)} (h : NumberCocycle b) :
    NumberAction ρ := by
  obtain ⟨K,u,a,_⟩ := h
  exact ⟨K,u,a⟩

def cocycle (s : Stage) (b : cocycles₁ (Rep.of ρ)) : cocycles₁ (Rep.of (action s ρ)) :=
  if h : ∀ g h, vec s (b (g*h) : V) = action s ρ g (vec s (b h : V)) + vec s (b g : V)
  then ⟨fun g => vec s (b g : V),(mem_cocycles₁_iff _).mpr h⟩ else 0

variable [Group.FG G]

theorem cocycle_eq (b : cocycles₁ (Rep.of ρ)) :
    ∀ᶠ s in atTop, ∀ g, (cocycle s b g : V) = vec s (b g : V) := by
  have t : Vectors (fun g => (b g : V)) (fun s g => vec s (b g : V)) :=
    fun i => ⟨(all_vectors b).mono fun _ h g => h g i,
      Eventually.of_forall fun _ _ => (coord_vec _ _ _).symm⟩
  have d := (t.reindex fun g : G × G => g.1*g.2).same
    ((((action_tracks ρ).reindex Prod.fst).act (t.reindex Prod.snd)).add (t.reindex Prod.fst))
    (fun g => (mem_cocycles₁_iff _).mp b.2 g.1 g.2)
  filter_upwards [d] with s h
  have q : ∀ g h, vec s (b (g*h) : V) = action s ρ g (vec s (b h : V)) + vec s (b g : V) :=
    fun g l => h (g,l)
  intro g
  unfold cocycle
  rw [dite_eq_left q]
  rfl

theorem cocycle_tracks (b : cocycles₁ (Rep.of ρ)) :
    Vectors (fun g => (b g : V)) (fun s g => (cocycle s b g : V)) := by
  intro i
  refine ⟨(all_vectors b).mono fun _ h g => h g i,?_⟩
  filter_upwards [cocycle_eq b] with s h
  intro g
  rw [h,coord_vec]

theorem number_of_coords (b : cocycles₁ (Rep.of ρ))
    (a : ∀ g i j, IsAlgebraic ℚ (entry i j (ρ g)))
    (c : ∀ g i, IsAlgebraic ℚ (coord i (b g : V))) : NumberCocycle b := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  have := fin.to_subtype
  let f (p : S × Idx V × Idx V) := entry p.2.1 p.2.2 (ρ p.1.val)
  let z (p : S × Idx V) := coord p.2 (b p.1.val : V)
  let U := Set.range f ∪ Set.range z
  have : Finite U := ((Set.finite_range f).union (Set.finite_range z)).to_subtype
  let K := IntermediateField.adjoin ℚ U
  have m : ∀ g i j, entry i j (ρ g) ∈ K := by
    apply entries_on gen K.toSubring
    intro g hg i j
    exact IntermediateField.subset_adjoin ℚ U (.inl ⟨(⟨g,hg⟩,i,j),rfl⟩)
  refine ⟨K,IntermediateField.finiteDimensional_adjoin ?_,m,cocycle_on gen K.toSubring m b ?_⟩
  · rintro _ (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact (a _ _ _).isIntegral
    exact (c _ _).isIntegral
  intro g hg i
  exact IntermediateField.subset_adjoin ℚ U (.inr ⟨(⟨g,hg⟩,i),rfl⟩)

theorem number_cocycle (b : cocycles₁ (Rep.of ρ)) :
    ∀ᶠ s in atTop, NumberCocycle (cocycle s b) := by
  filter_upwards [action_eq ρ,cocycle_eq b] with s e h
  apply number_of_coords
  · intro g i j
    rw [e,entry_op]
    exact algebraic _ _
  intro g i
  rw [h,coord_vec]
  exact algebraic _ _

end CatLib.Frobenius.AlgebraicPoints
