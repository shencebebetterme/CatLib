/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The statement follows quantum-topology 4934c65, Braid/Artin.
-/
module

public import CatLib.BraidGroup.Configuration.Generation
public import CatLib.BraidGroup.Configuration.Read
public import CatLib.BraidGroup.Configuration.Rotation
public import CatLib.BraidGroup.Garside.Invariants

/-! # Artin's presentation of the fundamental group of unordered plane configurations

Local lexicographic sorting gives a reduced permutation braid for each refinement.
This reads a word from a loop. The inverse sends a generator to a counterclockwise
half turn of its two points. Multiplication of loops traverses the left factor first.
-/

@[expose] public section

open Function Equiv CatLib.ArtinBraid

namespace CatLib.PlaneConfiguration

noncomputable section

/-- The presentation isomorphism, with explicit inverse given by local sorting. -/
def artinEquiv (m : ℕ) : GroupOn (m+1) ≃* Loops (m+1) where
  toFun := realize m
  invFun := read m
  left_inv := read_realize
  right_inv x := by
    obtain ⟨b,rfl⟩ := realize_surjective m x
    rw [read_realize]
  map_mul' := map_mul _

@[simp] theorem artinEquiv_generator {m : ℕ} (i : Fin m) :
    artinEquiv m (GroupOn.σ i) = loop (halfTwist i) :=
  (realize_generator i).trans (halfTwist_class i).symm

theorem halfTwists_generate (m : ℕ) :
    Subgroup.closure (Set.range fun i : Fin m => loop (halfTwist i)) = ⊤ := by
  have he := MonoidHom.range_eq_top.mpr (realize_surjective m)
  rw [MonoidHom.range_eq_map, ← GroupOn.closure_range_σ (m+1),
    MonoidHom.map_closure, ← Set.range_comp] at he
  simpa only [Function.comp_def, realize_generator, halfTwist_class] using! he

theorem noncommutative (m : ℕ) (h : 3 ≤ m+1) :
    ∃ x y : Loops (m+1), x * y ≠ y * x := by
  let a := GroupOn.σ (n := m+1) ⟨0,by omega⟩
  let b := GroupOn.σ (n := m+1) ⟨1,by omega⟩
  refine ⟨artinEquiv m a,artinEquiv m b,fun he => ?_⟩
  rw [← map_mul, ← map_mul] at he
  have hp := congrArg (fun x => (endpointPerm (m+1) x ⟨0,by omega⟩).val)
    ((artinEquiv m).injective he)
  simp [map_mul,a,b,GroupOn.endpointPerm_σ_apply_val] at hp

end
end CatLib.PlaneConfiguration
