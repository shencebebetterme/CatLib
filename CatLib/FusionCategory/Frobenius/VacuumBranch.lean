/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:01:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VacuumMotion

/-! # Branching of the restrictions of central units on short orbits -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped IntermediateField
open InducedUnit CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "e₀" => fusionUnitClass (C := C) ℂ


def Preserves (n : ℕ) (x : I) (W : Set I) (a : I) : Prop :=
  ∀ i ∈ piece C n x, ∀ j, (B).Occurs a i j → (i ∈ W ↔ j ∈ W)

theorem preserves_generated {G : Set I} (sub : G ⊆ T n) (base : ∀ a ∈ G, Preserves n x V a)
    (ha : (B).Generated G a) : Preserves n x V a := by
  have incl := (B).generated_subset (closed_stage (B) n) sub
  induction ha with
  | of_mem h => exact base _ h
  | @unit a h =>
    have e : a = fusionUnitClass ℂ := by
      by_contra ne
      have u : (B).basis (fusionUnitClass ℂ) = 1 := fusionClassBasis_unit ℂ
      rw [← u,Module.Basis.repr_self,Finsupp.single_eq_of_ne ne] at h
      exact h rfl
    subst a
    intro i _ j ij
    obtain rfl := ((B).occurs_unit_left (fusionClassBasis_unit ℂ) _ _).mp ij
    exact Iff.rfl
  | @dual b hb ih =>
    intro i hi j ij
    have hj := trans (B) (closed_stage (B) n) hi ⟨_,incl (.dual hb),ij⟩
    exact (ih j hj i (((B).occurs_left_dual b j i).mpr ij)).symm
  | @mul b c z hb hc bc h k =>
    intro i hi j ij
    obtain ⟨r,ir,rj⟩ := ((B).occurs_assoc b c i j).mp ⟨z,bc,ij⟩
    have hr := trans (B) (closed_stage (B) n) hi ⟨c,incl hc,ir⟩
    exact (k i hi r ir).trans (h r hr j rj)

def VacuumActor (p : PivotalStructure C) (n : ℕ) (a : I) : Prop :=
  a ∈ T n ∧ ∃ (σ : A) (u : SimpleClass (Center (stageCat C n).Category)),
    Vacuum (stageCat C n) p σ u ∧ localRow (stageCat C n) u a ≠ 0 ∧ σ (d a) ≠ d a

/-- Every nontrivial cut is crossed by an actual restriction constituent
or its dual, even when the orbit has dependent dimensions. -/
theorem vacuum_edge (p : PivotalStructure C) (hs : p.IsSpherical)
    (short : (O (n+1) x).card < 2 * finrank ℚ (orbitSpan (n+1) x))
    (out : x ∉ V) (hy : y ∈ piece C (n+1) x) (hit : y ∈ V) :
    ∃ a, VacuumActor p (n+1) a ∧ ∃ i ∈ piece C (n+1) x, i ∉ V ∧
      ∃ j ∈ piece C (n+1) x, j ∈ V ∧ ((B).Occurs a i j ∨ (B).Occurs ((B).dual a) i j) := by
  by_contra no
  have sub : detectors p (n+1) ⊆ T (n+1) := fun _ h => h.1
  have base : ∀ a ∈ detectors p (n+1), Preserves (n+1) x V a := by
    rintro a ⟨ha,σ,⟨u,row,h⟩,mv⟩ i hi j occ
    have vac : VacuumActor p (n+1) a :=
      ⟨ha,σ,u,h.resolve_right (fun other => other.1 (global_of_below_double p hs short)),row,mv⟩
    have hj := trans (B) (closed_stage (B) _) hi ⟨a,ha,occ⟩
    constructor
    · intro vi
      exact by_contra fun vj => no ⟨a,vac,j,hj,vj,i,hi,vi,
        Or.inr (((B).occurs_left_dual a i j).mp occ)⟩
    · intro vj
      exact by_contra fun vi => no ⟨a,vac,i,hi,vi,j,hj,vj,Or.inl occ⟩
  obtain ⟨a,ha,occ⟩ := detector_transitive p hs short hy
  exact out ((preserves_generated sub base ha x ((piece_eq_iff ..).mp rfl) y occ).mpr hit)


def LargeVacuumActor (p : PivotalStructure C) (n : ℕ) (a : I) : Prop :=
  a ∈ T n ∧ ∃ (σ : A) (u : SimpleClass (Center (stageCat C n).Category)),
    Vacuum (stageCat C n) p σ u ∧ localRow (stageCat C n) u a ≠ 0 ∧ σ (d a) ≠ d a ∧
      31/10 < ‖(F) / σ (F)‖

theorem VacuumActor.large (p : PivotalStructure C) (hs : p.IsSpherical)
    (scalar : ScalarTest s V l b) (actor : VacuumActor p (n+1) a)
    (edge : ∃ i ∈ piece C (n+1) x, i ∉ V ∧ ∃ j ∈ piece C (n+1) x, j ∈ V ∧
      ((B).Occurs a i j ∨ (B).Occurs ((B).dual a) i j)) :
    LargeVacuumActor p (n+1) a := by
  obtain ⟨ha,σ,u,vac,nz,mv⟩ := actor
  refine ⟨ha,σ,u,vac,nz,mv,?_⟩
  by_contra! small
  have other : σ (F) ≠ (F) := by
    intro eq
    have fixed : K (n+1) ≤ fixedBy σ := by
      rw [field_eq_global p hs n]
      exact adjoin_simple_le_iff.mpr eq
    exact mv (fixed ((field_mem (closed_stage (B) _)).mpr (member ha)))
  have ne : (e₀) ≠ a := by
    rintro rfl
    exact mv (by rw [simpleDimension_unit,map_one])
  have mem : (unitStage (n+1) x).mem a :=
    unitStage_iff.mpr ⟨ha,golden_safe (vac.golden other small nz ne) _⟩
  obtain ⟨i,hi,out,j,_,hit,occ⟩ := edge
  apply out
  apply (scalar_support scalar hi (z := j) ?_).mp hit
  rcases occ with o|o
  · exact ⟨a,mem,o⟩
  exact ⟨_,(unitStage _ _).dual a mem,o⟩

def Branch (p : PivotalStructure C) (n : ℕ) (x : I) (V : Set I) (l : ℕ) : Prop :=
  ∃ a, LargeVacuumActor p n a ∧ ∃ c ∈ ({a,(B).dual a} : Set I),
    ∃ i ∈ piece C n x, i ∉ V ∧ ∃ j ∈ piece C n x, j ∈ V ∧ (B).Occurs c i j ∧
      ((l : ℤ) ∣ PrimeOrbit.product c i j ∨ ∃ k ∈ V, k ≠ j ∧ (B).Occurs c i k)

theorem vacuum_branch (p : PivotalStructure C) (hs : p.IsSpherical)
    (scalar : ScalarTest s V l b) (test : PrimeOrbit.Test V l) (out : x ∉ V)
    (short : (O (n+1) x).card < 2 * finrank ℚ (orbitSpan (n+1) x)) :
    Branch p (n+1) x V l := by
  obtain ⟨y,hy,hit,_⟩ := test.meets n x
  obtain ⟨a,ha,i,hi,miss,j,hj,vis,occ⟩ := vacuum_edge p hs short out hy hit
  have large := VacuumActor.large (x := x) p hs scalar ha ⟨i,hi,miss,j,hj,vis,occ⟩
  have alt : ∃ c ∈ ({a,(B).dual a} : Set I), (B).Occurs c i j := by
    rcases occ with h|h
    · exact ⟨a,Or.inl rfl,h⟩
    exact ⟨_,Or.inr rfl,h⟩
  obtain ⟨c,hc,e⟩ := alt
  refine ⟨a,large,c,hc,i,hi,miss,j,hj,vis,e,or_iff_not_imp_right.mpr ?_⟩
  intro no
  apply test.coefficient (PrimeOrbit.missing_product miss c) vis
  intro k hk ne
  by_contra nz
  exact no ⟨k,hk,ne,(Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp nz))⟩

end CatLib.Frobenius.Tower.OrbitDegree
