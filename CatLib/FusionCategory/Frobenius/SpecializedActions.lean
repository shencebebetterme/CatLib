/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:50:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedOperators
public import CatLib.FusionCategory.Frobenius.CharacterFamily
public import CatLib.FusionCategory.Frobenius.TraceSplitting

/-! # Specializing representations of finitely generated groups -/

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

theorem entries_on {S : Set G} (gen : Submonoid.closure S = ⊤)
    (R : Subring ℂ) (m : ∀ g ∈ S, ∀ i j, entry i j (ρ g) ∈ R) :
    ∀ g, ∀ i j, entry i j (ρ g) ∈ R := by
  intro g
  have hg : g ∈ Submonoid.closure S := by rw [gen]; trivial
  induction hg using Submonoid.closure_induction with
  | mem g hg => exact m g hg
  | one =>
    intro i j
    rw [map_one,entry_one]
    split
    · exact one_mem _
    exact zero_mem _
  | mul g h _ _ u v =>
    intro i j
    rw [map_mul,entry_mul]
    exact Subring.sum_mem _ fun l _ => mul_mem (u i l) (v l j)

theorem cocycle_on {S : Set G} (gen : Submonoid.closure S = ⊤) (R : Subring ℂ)
    (m : ∀ g, ∀ i j, entry i j (ρ g) ∈ R) (b : cocycles₁ (Rep.of ρ))
    (n : ∀ g ∈ S, ∀ i, coord i (b g : V) ∈ R) :
    ∀ g, ∀ i, coord i (b g : V) ∈ R := by
  intro g
  have hg : g ∈ Submonoid.closure S := by rw [gen]; trivial
  induction hg using Submonoid.closure_induction with
  | mem g hg => exact n g hg
  | one =>
    intro i
    rw [cocycles₁_map_one,map_zero]
    exact zero_mem _
  | mul g h _ _ u v =>
    intro i
    have e : b (g*h) = ρ g (b h) + b g := (mem_cocycles₁_iff _).mp b.2 _ _
    rw [e,map_add,coord_apply]
    exact add_mem (Subring.sum_mem _ fun l _ => mul_mem (m _ i l) (v l)) (u i)

theorem op_one (s : Stage) : op s (1 : End ℂ V) = 1 := by
  apply op_ext
  intro i j
  rw [entry_op,entry_one]
  split <;> simp

/-- The auxiliary value at exceptional stages never enters the comparisons. -/
def action (s : Stage) (ρ : Representation ℂ G V) : Representation ℂ G V :=
  if h : ∀ g h, op s (ρ (g*h)) = op s (ρ g) * op s (ρ h) then
    { toFun := fun g => op s (ρ g)
      map_one' := by rw [map_one,op_one]
      map_mul' := h }
  else Representation.trivial ℂ G V

/-- The entries of all elements in the chosen basis lie in a single
number field. -/
def NumberAction (ρ : Representation ℂ G V) : Prop :=
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
    ∀ g i j, entry i j (ρ g) ∈ K

variable [Group.FG G]

theorem all_entries (ρ : Representation ℂ G V) :
    ∀ᶠ s in atTop, ∀ g i j, entry i j (ρ g) ∈ ring s := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  have := fin.to_subtype
  filter_upwards [eventually_all.mpr fun g : S => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_mem (entry i j (ρ g.val))] with s h
  exact entries_on gen (ring s).toSubring (fun g m => h ⟨g,m⟩)

theorem all_vectors (b : cocycles₁ (Rep.of ρ)) :
    ∀ᶠ s in atTop, ∀ g i, coord i (b g : V) ∈ ring s := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  have := fin.to_subtype
  filter_upwards [all_entries ρ,eventually_all.mpr fun g : S => eventually_all.mpr fun i =>
    eventually_mem (coord i (b g.val : V))] with s h w
  exact cocycle_on gen (ring s).toSubring h b (fun g m => w ⟨g,m⟩)

theorem action_eq (ρ : Representation ℂ G V) :
    ∀ᶠ s in atTop, ∀ g, action s ρ g = op s (ρ g) := by
  have t : Operators (fun g => ρ g) (fun s g => op s (ρ g)) :=
    fun i j => ⟨(all_entries ρ).mono fun _ h g => h g _ _,
      Eventually.of_forall fun _ _ => (entry_op _ _ _ _).symm⟩
  have d := (t.reindex fun g : G × G => g.1*g.2).same
    ((t.reindex Prod.fst).mul (t.reindex Prod.snd)) (fun _ => map_mul ρ _ _)
  filter_upwards [d] with s h
  have q : ∀ g h, op s (ρ (g*h)) = op s (ρ g) * op s (ρ h) := fun g l => h (g,l)
  intro g
  unfold action
  rw [dite_eq_left q]
  rfl

theorem action_tracks (ρ : Representation ℂ G V) :
    Operators (fun g => ρ g) (fun s g => action s ρ g) := by
  intro i j
  refine ⟨(all_entries ρ).mono fun _ h g => h g i j,?_⟩
  filter_upwards [action_eq ρ] with s h
  intro g
  rw [h,entry_op]

theorem number_of_entries (a : ∀ g i j, IsAlgebraic ℚ (entry i j (ρ g))) : NumberAction ρ := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  have := fin.to_subtype
  let f (p : S × Idx V × Idx V) := entry p.2.1 p.2.2 (ρ p.1.val)
  let K := IntermediateField.adjoin ℚ (Set.range f)
  refine ⟨K,IntermediateField.finiteDimensional_adjoin ?_,entries_on gen K.toSubring ?_⟩
  · rintro _ ⟨p,rfl⟩
    exact (a _ _ _).isIntegral
  intro g hg i j
  exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range.mpr ⟨(⟨g,hg⟩,i,j),rfl⟩)

theorem number_action (ρ : Representation ℂ G V) :
    ∀ᶠ s in atTop, NumberAction (action s ρ) := by
  filter_upwards [action_eq ρ] with s h
  apply number_of_entries
  intro g i j
  rw [h,entry_op]
  exact algebraic _ _

end CatLib.Frobenius.AlgebraicPoints
