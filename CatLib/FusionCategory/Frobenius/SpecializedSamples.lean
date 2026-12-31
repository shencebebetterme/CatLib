/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:57:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AugmentedEquations

/-! # Four- and five-point cocycles over one number field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

open Sphere Hodge Hodge.Weighted External groupCohomology
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Growth.Association

def NumberSample (d : Sample r V) : Prop :=
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
    (∀ g i j, entry i j (d.ρ g) ∈ K) ∧ (∀ g i, coord i (d.b g : V) ∈ K) ∧
    (∀ g i j, entry i j (d.σ g) ∈ K) ∧ (∀ g i, coord i (d.c g : V) ∈ K) ∧
    ∀ i, coord i d.z ∈ K

theorem number_sample_of (d : Sample r V) (b : NumberCocycle d.b) (c : NumberCocycle d.c)
    (z : ∀ i, IsAlgebraic ℚ (coord i d.z)) : NumberSample d := by
  obtain ⟨K,u,f,g⟩ := b
  obtain ⟨L,v,m,n⟩ := c
  let T := Set.range (fun i => coord i d.z)
  let M := IntermediateField.adjoin ℚ T
  have w : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (z i).isIntegral)
  have k : K ≤ (K ⊔ L) ⊔ M := le_sup_left.trans le_sup_left
  have l : L ≤ (K ⊔ L) ⊔ M := le_sup_right.trans le_sup_left
  have t : M ≤ (K ⊔ L) ⊔ M := le_sup_right
  exact ⟨(K ⊔ L) ⊔ M,inferInstance,fun x i j => k (f x i j),fun x i => k (g x i),
    fun x i j => l (m x i j),fun x i => l (n x i),
    fun i => t (IntermediateField.subset_adjoin ℚ T (Set.mem_range_self i))⟩

namespace Problem

variable (d : Sample r V)

def Good (s : Stage) : Prop :=
  (action s d.ρ).IsSemisimpleRepresentation ∧ (action s d.σ).IsSemisimpleRepresentation

theorem eventually_good : ∀ᶠ s in atTop, Good d s := by
  have := ordered_fg r 4
  have := ordered_fg r 5
  filter_upwards [action_ss d.ρ,action_ss d.σ] with s h k
  exact ⟨h.mpr d.ss,k.mpr d.semi⟩

def sample (s : Stage) : Sample r V :=
  if g : Good d s then
    ⟨action s d.ρ,g.1,cocycle s d.b,action s d.σ,g.2,cocycle s d.c,vec s d.z⟩ else d

theorem numbers : ∀ᶠ s in atTop, NumberSample (sample d s) := by
  have := ordered_fg r 4
  have := ordered_fg r 5
  filter_upwards [eventually_good d,number_cocycle d.b,number_cocycle d.c] with s h b c
  unfold sample
  rw [dite_eq_left h]
  refine number_sample_of ⟨action s d.ρ,h.1,cocycle s d.b,action s d.σ,h.2,cocycle s d.c,
    vec s d.z⟩ b c ?_
  intro i
  change IsAlgebraic ℚ (coord i (vec s d.z))
  rw [coord_vec]
  exact algebraic _ _

theorem five : Operators (fun g => d.ρ g) (fun s g => (sample d s).ρ g) := by
  have := ordered_fg r 5
  intro i j
  have t := action_tracks d.ρ i j
  refine ⟨t.mem,?_⟩
  filter_upwards [t.eq,eventually_good d] with s h k
  unfold sample
  rw [dite_eq_left k]
  exact h

theorem four : Operators (fun g => d.σ g) (fun s g => (sample d s).σ g) := by
  have := ordered_fg r 4
  intro i j
  have t := action_tracks d.σ i j
  refine ⟨t.mem,?_⟩
  filter_upwards [t.eq,eventually_good d] with s h k
  unfold sample
  rw [dite_eq_left k]
  exact h

theorem on_five : Vectors (fun g => (d.b g : V)) (fun s g => ((sample d s).b g : V)) := by
  have := ordered_fg r 5
  intro i
  have t := cocycle_tracks d.b i
  refine ⟨t.mem,?_⟩
  filter_upwards [t.eq,eventually_good d] with s h k
  unfold sample
  rw [dite_eq_left k]
  exact h

theorem on_four : Vectors (fun g => (d.c g : V)) (fun s g => ((sample d s).c g : V)) := by
  have := ordered_fg r 4
  intro i
  have t := cocycle_tracks d.c i
  refine ⟨t.mem,?_⟩
  filter_upwards [t.eq,eventually_good d] with s h k
  unfold sample
  rw [dite_eq_left k]
  exact h

theorem vector {I : Type} :
    Vectors (fun _ : I => d.z) (fun s _ => (sample d s).z) := by
  intro i
  refine ⟨(eventually_mem _).mono fun _ h _ => h,?_⟩
  filter_upwards [eventually_good d] with s h
  intro j
  unfold sample
  rw [dite_eq_left h]
  exact (coord_vec _ _ _).symm

theorem coboundary : Vectors (diff d.σ d.z) (fun s => diff (sample d s).σ (sample d s).z) :=
  ((four d).act (vector d)).sub (vector d)

end Problem

end CatLib.Frobenius.AlgebraicPoints
