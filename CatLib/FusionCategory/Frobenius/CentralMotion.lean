/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:58:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StagePositive
public import CatLib.FusionCategory.Frobenius.StableField

/-! # A categorical crossing for one prime at every adjoint stage

At every stage we use either the Galois vacuum, a unit in the integral
Grothendieck ring of the center, or the positive character constituent
of the induced unit. The latter is needed only outside global conjugacy.
-/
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

variable {P : Ideal (integralClosure ℤ ℂ)} {W : Set (SimpleClass C)}

def Detected (p : PivotalStructure C) (n : ℕ) (σ : A) (a : I) : Prop :=
  ∃ u : SimpleClass (Center (stageCat C n).Category), localRow (stageCat C n) u a ≠ 0 ∧
    (Vacuum (stageCat C n) p σ u ∨ (¬ GlobalConjugacy C ∧ PositiveRow (stageCat C n) p u))

theorem detected_actor (p : PivotalStructure C) (hs : p.IsSpherical) (σ : A)
    (mv : ¬ K (n+1) ≤ fixedBy σ) :
    ∃ a ∈ T (n+1), Detected p (n+1) σ a ∧ σ (d a) ≠ d a := by
  let v := simpleDoubleDualIso (C := C) ℂ
  let S := stageCat C (n+1)
  by_cases fix : σ (D v / σ (D v)) = D v / σ (D v)
  · have other := moves_ratio p hs v σ mv fix
    obtain ⟨u,pos,e⟩ := stage_positive p hs v (n+1)
    obtain ⟨a,ha,r,m⟩ := moved_constituent S p hs u σ (by rw [e]; exact other)
    have no : ¬ GlobalConjugacy C := fun conj => conj.vacuum_moves p hs v σ mv fix
    exact ⟨a,by rw [← stageCat_mem]; exact ha,⟨u,r,Or.inr ⟨no,pos⟩⟩,m⟩
  obtain ⟨u,vac,e⟩ := stage_vacuum p hs v (n+1) σ
  obtain ⟨a,ha,r,m⟩ := moved_constituent S p hs u σ (by rw [e]; exact fix)
  exact ⟨a,by rw [← stageCat_mem]; exact ha,⟨u,r,Or.inl vac⟩,m⟩

def Crosses (n : ℕ) (x : I) (V : Set I) (a : I) : Prop :=
  ∃ i ∈ piece C n x ∩ V, d a * d i ∉ space (piece C n x ∩ V) ∧
    ∃ j ∈ piece C n x, j ∉ V ∧ (B).Occurs a i j

def CentralMotion (p : PivotalStructure C) (σ : A) : Prop :=
  ∀ m, ∃ a ∈ T (m+1), Detected p (m+1) σ a ∧ σ (d a) ≠ d a ∧
    ∀ y U, stableField (m+1) y U ≤ fixedBy σ → Crosses (m+1) y U a

theorem central_motion (p : PivotalStructure C) (hs : p.IsSpherical) (σ : A)
    (mv : ¬ K (n+1) ≤ fixedBy σ) : CentralMotion p σ := by
  intro m
  have same : K (m+1) = K (n+1) := (field_eq_global p hs m).trans (field_eq_global p hs n).symm
  obtain ⟨a,ha,det,move⟩ := detected_actor (n := m) p hs σ (by rwa [same])
  exact ⟨a,ha,det,move,fun y U fix => crosses_of_moved σ fix ha move⟩

theorem detects_split (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (place : AtPlace s b l P) (sub : V ⊆ W)
    (thin : space (piece C (n+1) x ∩ W) ≠ orbitSpan (n+1) x) :
    ∃ σ : A, stableField (n+1) x W ≤ fixedBy σ ∧
      contraction P (K (n+1)) ≠ P.comap (conjugateEmbedding (K (n+1)) σ) ∧ CentralMotion p σ := by
  have move : MovesOver (K (n+1)) (stableField (n+1) x W) P := by
    by_contra stay
    apply thin
    refine le_antisymm (space_subset Set.inter_subset_left) ?_
    exact relative_generation test place
      (show stableField (n+1) x W ≤ K (n+1) from inf_le_left) stay x _ (fun _ ht => ht.2)
      (fun i hi hit => member (U := piece C (n+1) x ∩ W) ⟨hi,sub hit⟩)
  obtain ⟨σ,fix,ne⟩ := move
  refine ⟨σ,fix,ne,central_motion (n := n) p hs σ ?_⟩
  intro all
  apply ne
  have h : conjugateEmbedding (K (n+1)) σ = algebraicEmbedding (K (n+1)) := by
    apply RingHom.ext
    intro t
    exact Subtype.ext (all t.val.property)
  rw [h]
  rfl

end CatLib.Frobenius.Tower.OrbitDegree
