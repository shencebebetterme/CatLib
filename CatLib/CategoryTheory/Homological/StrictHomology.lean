/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1462.
-/
module

public import CatLib.CategoryTheory.Homological.DegreeHomology
public import CatLib.CategoryTheory.Homological.StrictChains

@[expose] public section

/-! # Strict chains compute the homology of the face complex -/

namespace CatLib.StrictChains



variable {k : Type*} [CommRing k] {X : ℕ → Type*} [∀ n, AddCommGroup (X n)]
  [∀ n, Module k (X n)] (S : FaceData k X) (O : Type*) [LinearOrder O]

/-- The module of strict chains. -/
noncomputable def strictModule (n : ℕ) : Submodule k (Chains O X n) :=
  Finsupp.supported (X n) k {v | StrictAnti v}

variable {O}

theorem mem_strictModule {n : ℕ} {z : Chains O X n} :
    z ∈ strictModule (k := k) (X := X) O n ↔ IsStrict n z := by
  simp [strictModule, Finsupp.mem_supported, IsStrict, Set.subset_def]

theorem bd_mem_strictModule (n : ℕ) {z : Chains O X (n + 1)}
    (hz : z ∈ strictModule (k := k) (X := X) O (n + 1)) :
    bd S n z ∈ strictModule (k := k) (X := X) O n := by
  rw [← z.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  rw [bd_single]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact mem_strictModule.2 (isStrict_single
    ((mem_strictModule.1 hz v (Finsupp.mem_support_iff.1 hv)).comp_strictMono
      (Fin.strictMono_succAbove i)) _)

variable (O)

/-- The differential on strict chains. -/
noncomputable def strictBd (n : ℕ) :
    strictModule (k := k) (X := X) O (n + 1) →ₗ[k] strictModule (k := k) (X := X) O n :=
  (bd S n).restrict fun _ h => bd_mem_strictModule S n h

/-- The strict chains of a linear order without largest element compute the homology of the
alternating face complex. -/
theorem exists_homologyEquiv [Nonempty O] [NoMaxOrder O] (n : ℕ) :
    Nonempty (DegreeHomology (G := fun i => strictModule (k := k) (X := X) O i) (strictBd S O) n
      ≃ₗ[k] DegreeHomology (faceSum S) n) := by
  refine exists_degreeHomology_equiv (G := fun i => strictModule (k := k) (X := X) O i)
    (dG := strictBd S O) (dH := faceSum S)
    (fun i => (augment (k := k) i).comp (strictModule (k := k) (X := X) O i).subtype)
    (fun i x => augment_bd S i x.1) n ?_ ?_
  · intro x hx
    rintro ⟨y, hy⟩
    cases n with
    | zero =>
      obtain ⟨u, hu, hux⟩ := exists_boundary_of_augment_zero S x.1 y hy.symm
      exact ⟨⟨u, mem_strictModule.2 hu⟩, Subtype.ext hux⟩
    | succ n =>
      obtain ⟨u, hu, hux⟩ := exists_boundary_of_augment S n x.1 (mem_strictModule.1 x.2)
        (congrArg Subtype.val (LinearMap.mem_ker.1 hx)) y hy.symm
      exact ⟨⟨u, mem_strictModule.2 hu⟩, Subtype.ext hux⟩
  · intro y hy
    cases n with
    | zero =>
      obtain ⟨z, hz, rfl⟩ := exists_augment_eq (k := k) (O := O) y
      exact ⟨⟨z, mem_strictModule.2 hz⟩, Submodule.mem_top,
        0, by rw [map_zero, LinearMap.comp_apply, Submodule.subtype_apply, sub_self]⟩
    | succ n =>
      obtain ⟨z, hz, hzc, w, hw⟩ :=
        exists_cycle_augment_sub (O := O) S n y (LinearMap.mem_ker.1 hy)
      exact ⟨⟨z, mem_strictModule.2 hz⟩, LinearMap.mem_ker.2 (Subtype.ext hzc), w, hw⟩

end CatLib.StrictChains
