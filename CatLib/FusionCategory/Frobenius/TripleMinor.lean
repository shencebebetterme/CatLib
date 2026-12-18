/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:00:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SeparatedColumns
public import CatLib.FusionCategory.Frobenius.TripleRank

/-! # A nonzero integer certificate on every three-label orbit

For any spherical structure, motion of one intrinsic squared norm
forces a nonzero ordinary fusion minor at each label in each triple.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ} {x y z a b : SimpleClass C}

structure Triple (n : ℕ) (x y z : I) : Prop where
  yx : y ≠ x
  zx : z ≠ x
  yz : y ≠ z
  orbit : piece C n x = {x,y,z}

theorem triple_of_motion {i : I}
    (motion : DyadicMotion (IntrinsicSphericalization.simpleDimension C i ^ 2))
    (small : (univ.filter (· ∈ piece C n x)).card ≤ 3) :
    ∃ y z, Triple n x y z ∧ normSeparated y z := by
  obtain ⟨y,hy,z,hz,yx,zx,yz⟩ := orbit_triples motion n x
  refine ⟨y,z,⟨yx.ne,zx.ne,yz.ne,?_⟩,yz⟩
  have hx := (piece_eq_iff n x x).mp rfl
  have sub : ({x,y,z} : Finset I) ⊆ univ.filter (· ∈ piece C n x) := by
    simp [insert_subset_iff,hx,hy,hz]
  have card : ({x,y,z} : Finset I).card = 3 := by
    simp [yx.ne.symm,zx.ne.symm,yz.ne]
  have eq := eq_of_subset_of_card_le sub (small.trans_eq card.symm)
  ext j
  simpa using (show j ∈ univ.filter (· ∈ piece C n x) ↔ j ∈ ({x,y,z} : Finset I) by rw [eq])

theorem Triple.extend (h : Triple n x y z) (p : PivotalStructure C) (hs : p.IsSpherical)
    (sep : normSeparated y z) (ay : (B).Occurs a x y) :
    ∃ b ∈ T n, minorTwo a b x y z ≠ 0 := by
  let S := ClosedSimpleClasses.generated ℂ (T n)
  have eq : T n = S.mem := Set.Subset.antisymm
    (fun _ hi => BasedRingData.Generated.of_mem hi)
    ((B).generated_subset (closed_stage (B) n) (Set.Subset.refl _))
  have orb : Tower.orbit (B) S.mem x = {x,y,z} := by rw [← eq]; exact h.orbit
  rw [eq]
  exact separated_columns p hs S x y z (by rw [orb]; simp) (by rw [orb]; simp) sep a ay

theorem Triple.minor (h : Triple (n+1) x y z)
    (ha : a ∈ T (n+1)) (hb : b ∈ T (n+1)) {m : ℤ} (dvd : minorTwo a b x y z ∣ m * (g : ℤ)) :
    Minor x m := by
  have cover (j : I) (hj : j ∈ piece C (n+1) x) (ne : j ≠ x) : j ∈ Set.range ![y,z] := by
    rw [h.orbit] at hj
    rcases (show j = x ∨ j = y ∨ j = z from hj) with e|e|e
    · exact (ne e).elim
    · exact ⟨0,e.symm⟩
    exact ⟨1,e.symm⟩
  refine ⟨n,x,2,![y,z],![a,b],cover,?_,?_⟩
  · intro i j occ
    have mem : (![a,b] : Fin 2 → I) i ∈ T (n+1) := by fin_cases i; exact ha; exact hb
    exact cover j ⟨_,mem,occ⟩
  rw [Matrix.det_fin_two]
  exact dvd

theorem nonzero_minor (p : PivotalStructure C) (hs : p.IsSpherical) {i : I}
    (motion : DyadicMotion (IntrinsicSphericalization.simpleDimension C i ^ 2))
    (small : (univ.filter (· ∈ piece C (n+1) x)).card ≤ 3) :
    ∃ m : ℤ, m ≠ 0 ∧ Minor x m := by
  obtain ⟨y,z,h,sep⟩ := triple_of_motion motion small
  have hy : y ∈ piece C (n+1) x := by rw [h.orbit]; simp
  obtain ⟨a,ha,ay⟩ := hy
  obtain ⟨b,hb,nz⟩ := h.extend p hs sep ay
  exact ⟨_,nz,h.minor ha hb (dvd_mul_right _ _)⟩

end PrimeOrbit
end CatLib.Frobenius.Tower
