/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:53:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedPrimitives
public import CatLib.FusionCategory.Frobenius.AdicIrreducible

/-! # Preservation of irreducibility under specialization -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 155000

variable {I J G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [Group G] {ρ : Representation ℂ G V}
open groupCohomology

abbrev Cells (V : Type) [AddCommGroup V] [Module ℂ V] := Idx V × Idx V

def table (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    End ℂ V →ₗ[ℂ] (Cells V → ℂ) := LinearMap.pi fun p => entry p.1 p.2

theorem table_injective : Injective (table V) := fun _ _ h => op_ext fun i j => congrFun h (i,j)

theorem table_onto : Surjective (table V) := by
  intro x
  refine ⟨Matrix.toLin (base V) (base V) (Matrix.of fun i j => x (i,j)),?_⟩
  ext p
  change entry p.1 p.2 _ = _
  rw [entry_eq,LinearMap.toMatrix_toLin]
  rfl

theorem full_iff (ρ : Representation ℂ G V) :
    Submodule.span ℂ (Set.range ρ) = ⊤ ↔
      ∀ p : Cells V, Pi.basisFun ℂ (Cells V) p ∈
        Submodule.span ℂ (Set.range fun g => table V (ρ g)) := by
  rw [← (Submodule.map_injective_of_injective table_injective).eq_iff,
    Submodule.map_span,Submodule.map_top,LinearMap.range_eq_top.mpr table_onto,
    ← Set.range_comp]
  constructor
  · intro e p
    exact e.ge (Submodule.mem_top)
  intro h
  apply top_unique
  rw [← (Pi.basisFun ℂ (Cells V)).span_eq]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)

theorem Tracks.basis [Finite I] (i : I) :
    Tracks (Pi.basisFun ℂ I i) (fun _ => Pi.basisFun ℂ I i) := by
  constructor
  · exact (Tracks.of_finite _).mem
  refine Eventually.of_forall fun s j => ?_
  rw [Pi.basisFun_apply,Pi.single_apply]
  split <;> simp

theorem Operators.entries {a : I → End ℂ V} {A : Stage → I → End ℂ V}
    (h : Operators a A) : Tracks (fun p : I × Cells V => table V (a p.1) p.2)
      (fun s p => table V (A s p.1) p.2) := by
  have k : Tracks (fun p : Cells V × I => table V (a p.2) p.1)
      (fun s p => table V (A s p.2) p.1) := by
    apply Tracks.assemble (a := fun p : Cells V => fun g => entry p.1 p.2 (a g))
      (A := fun s (p : Cells V) g => entry p.1 p.2 (A s g))
    exact fun p => h p.1 p.2
  exact k.reindex Prod.swap

variable [Group.FG G]

theorem action_full (ρ : Representation ℂ G V) :
    ∀ᶠ s in atTop, Submodule.span ℂ (Set.range (action s ρ)) = ⊤ ↔
      Submodule.span ℂ (Set.range ρ) = ⊤ := by
  have k (i : Cells V) : ∀ᶠ s in atTop,
      Pi.basisFun ℂ (Cells V) i ∈ Submodule.span ℂ (Set.range fun g => table V (action s ρ g)) ↔
      Pi.basisFun ℂ (Cells V) i ∈ Submodule.span ℂ (Set.range fun g => table V (ρ g)) :=
    (Tracks.basis i).columns_iff (action_tracks ρ).entries ⊤ (fun _ => Submodule.mem_top)
  filter_upwards [eventually_all.mpr k] with s w
  rw [full_iff,full_iff]
  exact forall_congr' w

theorem action_simple (h : ρ.IsIrreducible) :
    ∀ᶠ s in atTop, (action s ρ).IsIrreducible := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  filter_upwards [action_full ρ] with s e
  exact External.Companion.irreducible_of_operators (e.mpr (External.Companion.span_operators ρ h))

end CatLib.Frobenius.AlgebraicPoints
