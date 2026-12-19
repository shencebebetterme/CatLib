/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:51:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTriangleSpectrum

/-! # Counting partial solutions inside a prescribed coefficient subspace -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect



variable {W : Type} [AddCommGroup W] [Module ℂ W]

variable (M : S → End ℂ W) (H : Submodule ℂ W)

/-- Keep a reference row a. On all retained rows the image must be the
same as on a. The restriction to H is imposed on the input. -/
def slice (p q a : S) (J : Finset S) : Submodule ℂ W :=
  H ⊓ ⨅ i ∈ active p q, ⨅ (_ : i ∉ J), LinearMap.ker (M i - M a)

theorem mem_slice {a : S} {J : Finset S} {v : W} :
    v ∈ slice M H p q a J ↔ v ∈ H ∧ ∀ i ∈ active p q, i ∉ J → M i v = M a v := by
  simp only [slice,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,
    LinearMap.sub_apply,sub_eq_zero]

def valueMap (p q a : S) : W →ₗ[ℂ] W ⧸ testValues M (active p q) :=
  (testValues M (active p q)).mkQ.comp (M a - 1)

/-- The kernel includes all partial solutions whose value can be
realized globally, even if a global solution is only available outside H. -/
def sliceKernel (p q a j : S) :=
  slice M H p q a {j} ⊓ LinearMap.ker (valueMap M p q a)

theorem empty_le_sliceKernel (p q a j : S) :
    slice M H p q a ∅ ≤ sliceKernel M H p q a j := by
  intro v hv
  obtain ⟨h,t⟩ := (mem_slice M H).mp hv
  refine ⟨(mem_slice M H).mpr ⟨h,fun i hi _ => t i hi (by simp)⟩,?_⟩
  apply LinearMap.mem_ker.mpr
  change (testValues M (active p q)).mkQ (M a v - v) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,fun i hi => by rw [t i hi (by simp)]⟩

variable [FiniteDimensional ℂ W]

def sliceLoss (p q a j : S) : ℕ :=
  finrank ℂ (sliceKernel M H p q a j) - finrank ℂ (slice M H p q a ∅)

theorem slice_dim {U : Type} [AddCommGroup U] [Module ℂ U]
    (A : Submodule ℂ W) (F : W →ₗ[ℂ] U) :
    finrank ℂ (A.map F) + finrank ℂ ↥(A ⊓ LinearMap.ker F) = finrank ℂ A := by
  let G := F.comp A.subtype
  have image : LinearMap.range G = A.map F := by
    ext v
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩
  have ker : (LinearMap.ker G).map A.subtype = A ⊓ LinearMap.ker F := by
    ext v
    exact ⟨fun ⟨x,h,e⟩ => e ▸ (show x.val ∈ A ⊓ LinearMap.ker F from ⟨x.property,h⟩),
      fun h => ⟨⟨v,h.1⟩,h.2,rfl⟩⟩
  rw [← image,← ker,Submodule.finrank_map_subtype_eq,G.finrank_range_add_finrank_ker]

local notation "Y" => slice M H p q

theorem slice_count (a : S) (J : Finset S) (cost : S → ℕ)
    (lower : ∀ j ∈ J, cost j ≤ finrank ℂ ((Y a {j}).map (valueMap M p q a))) :
    finrank ℂ (Y a ∅) + ∑ j ∈ J, (sliceLoss M H p q a j + cost j) ≤ finrank ℂ (Y a J) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have prev := ih fun i hi => lower i (Finset.mem_insert_of_mem hi)
    have gap := lower j (Finset.mem_insert_self _ _)
    have ker := slice_dim (Y a {j}) (valueMap M p q a)
    have small := Submodule.finrank_mono (empty_le_sliceKernel M H p q a j)
    have both : Y a J ⊓ Y a {j} ≤ Y a ∅ := by
      intro v hv
      obtain ⟨h,u⟩ := (mem_slice M H).mp hv.1
      have t := ((mem_slice M H).mp hv.2).2
      refine (mem_slice M H).mpr ⟨h,fun i hi _ => ?_⟩
      by_cases e : i = j
      · subst i; exact u j hi hj
      exact t i hi (by simpa using e)
    have mono {A A' : Finset S} (le : A ⊆ A') : Y a A ≤ Y a A' := by
      intro v hv
      obtain ⟨h,u⟩ := (mem_slice M H).mp hv
      exact (mem_slice M H).mpr ⟨h,fun i hi out => u i hi (fun t => out (le t))⟩
    have upper : Y a J ⊔ Y a {j} ≤ Y a (insert j J) :=
      sup_le (mono (Finset.subset_insert _ _)) (mono (by simp))
    have := Submodule.finrank_sup_add_finrank_inf_eq (Y a J) (Y a {j})
    have lo := Submodule.finrank_mono both
    have up := Submodule.finrank_mono upper
    rw [Finset.sum_insert hj]
    unfold sliceLoss sliceKernel at *
    omega

end CatLib.Frobenius.External.Chord.PacketTest
