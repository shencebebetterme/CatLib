/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:00:36 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.DependentOrbitWeights
public import CatLib.FusionCategory.Frobenius.PentagonSpecialization

/-! # Specializing a finite family of chambers together

Every row index and coefficient space can vary with the test. The single
four-point weight is shared even between tests in different lengths.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

open External.Companion External.Companion.Weights Association Sphere Hodge External
variable {ℓ r : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ι : Type} [Fintype ι] {n : ι → ℕ} {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    {A : ∀ i, Representation ℂ (Ordered r (n i)) (V i)}

    {Y : ∀ i, Point κ → Representation ℂ (Ordered r (n i)) (V i)}
    {Q : ∀ i, Packets (n i)}

open Hodge.Weighted

namespace Table

local instance : Fintype Side := Fintype.ofFinite _

theorem specialize (v : ∀ i, VariesAction (Y i))
    (s : ∀ χ, ∃ μ, ∀ i, FaceConditions (Q i) μ (Y i (atRoots κ χ))) :
    Generic fun φ => ∃ μ, ∀ i, FaceConditions (Q i) μ (Y i φ) := by
  choose S gen fin using fun i => Monoid.fg_iff.mp
    (Group.fg_iff_monoid_fg.mp (ordered_fg r (n i)))
  have : ∀ i, Finite (S i) := fun i => (fin i).to_subtype
  let a (i) := Classical.choice (exists_reader (v i) (gen i))
  let H (i) (φ : Point κ) := defects (equations (a i) φ) (vertices (Q i) (Y i φ))
  have h (i) (j) : Varies (fun φ => H i φ j) := by
    refine Varies.hom fun x => ?_
    rcases j with f | ⟨j,b,y⟩
    · exact varies_vertices (Q i) (v i) (f x)
    exact ((varies_equations (a i) (v i) j x).map b).smul (Varies.const y)
  have t := generic_shared H (fun i => coefficient (Q i) (a i)) (fun i => rhs (Q i) (a i))
    h (fun i g => Varies.hom (varies_coeff (Q i) (a i) (v i) g))
    (fun i => Varies.hom (varies_target (Q i) (a i) (v i))) (by
      intro χ
      obtain ⟨μ,k⟩ := s χ
      exact ⟨μ,fun i => (solves (Q i) (a i) _ μ).mpr (k i)⟩)
  exact t.mono fun φ ⟨μ,k⟩ => ⟨μ,fun i => (solves (Q i) (a i) _ μ).mp (k i)⟩

end Table

end CatLib.Frobenius.Growth.Torus
