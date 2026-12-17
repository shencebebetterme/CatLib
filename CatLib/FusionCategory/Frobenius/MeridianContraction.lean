/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:18:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Meridian
public import CatLib.FusionCategory.Frobenius.CyclicContraction
public import Mathlib.LinearAlgebra.Multilinear.Basic
import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-!
# Simultaneous resolution of all edges outside a spanning tree

In Lemma 5.2 of Hexagon 2612.01644v2, the remaining slots after the tree
joins form a multilinear functional. Expanding every unit projector in
meridians costs one global dimension per slot. The integrality of the
resolved link values is an input, and includes all choices of colors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Semisimple Module BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : Type*} [Field k] {δ : k} {I : Type*} [Fintype I]

/-- Resolve all slots simultaneously, including the case of no remaining
slots. The modules and even the color sets may vary with the slot. -/
theorem integral_multilinear_resolution {M : I → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] {J : I → Type*} [∀ i, Fintype (J i)]
    (L : MultilinearMap k M k) (a : ∀ i, M i)
    (d : ∀ i, J i → k) (m : ∀ i, J i → M i)
    (resolve : ∀ i, δ • a i = ∑ j, d i j • m i j)
    (hd : ∀ i j, IsIntegral ℤ (d i j))
    (links : ∀ c : ∀ i, J i, IsIntegral ℤ (L (fun i ↦ m i (c i)))) :
    IsIntegral ℤ (δ ^ Fintype.card I * L a) := by
  have eq : δ ^ Fintype.card I * L a =
      ∑ c : ∀ i, J i, (∏ i, d i (c i)) * L (fun i ↦ m i (c i)) := by
    calc
      _ = L (fun i ↦ δ • a i) := by
        rw [L.map_smul_univ (fun _ ↦ δ) a, Finset.prod_const, Finset.card_univ, smul_eq_mul]
      _ = L (fun i ↦ ∑ j, d i j • m i j) := congrArg L (funext resolve)
      _ = _ := by
        rw [L.map_sum (fun i j ↦ d i j • m i j)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [L.map_smul_univ (fun i ↦ d i (c i)) (fun i ↦ m i (c i)), smul_eq_mul]
  rw [eq]
  exact IsIntegral.sum _ fun c _ ↦ (IsIntegral.prod _ fun i _ ↦ hd i (c i)).mul (links c)

section Ribbon
variable [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] [BraidedCategory C]
    {r : RibbonStructure C} (h : MeridianExpansion k r δ)
local notation "p" => r.toBraidingTwist.toPivotal
local notation "Π₁" => simpleSupportProjector k (· = fusionUnitClass k)
include h

theorem MeridianExpansion.projector (X Y : C) :
    δ • (Π₁).app (Y ⊗ (Xᘁ : C)) =
      weightedEncircling k r (ribbonSimpleDimensionOver k r) (Y ⊗ (Xᘁ : C)) := by
  let b := finBasis k (X ⟶ Y)
  obtain ⟨g, hg, eq⟩ := h b
  rw [inverseTrace_projector k p b g hg] at eq
  exact eq

variable (X Y : I → C)
local notation "Z" => fun i : I ↦ Y i ⊗ ((X i)ᘁ : C)
variable (L : MultilinearMap k (fun i ↦
      (Y i ⊗ ((X i)ᘁ : C) ⟶ Y i ⊗ ((X i)ᘁ : C))) k)
    (links : ∀ c : I → SimpleClass C,
      IsIntegral ℤ (L (fun i ↦ pivotalPartialRight r.toBraidingTwist.toPivotal
        (doubleBraiding (Y i ⊗ ((X i)ᘁ : C)) (c i).rep).hom)))
include links

/-- The slots are endomorphisms of distinct tensor words. The functional
need not be symmetric in any two slots. -/
theorem MeridianExpansion.integral_projectors :
    IsIntegral ℤ (δ ^ Fintype.card I * L (fun i ↦ (Π₁).app ((Z) i))) := by
  exact integral_multilinear_resolution (J := fun _ ↦ SimpleClass C) L _
    (fun _ ↦ ribbonSimpleDimensionOver k r)
    (fun i j ↦ pivotalPartialRight p (doubleBraiding ((Z) i) j.rep).hom)
    (fun i ↦ h.projector (X i) (Y i)) (fun _ j ↦ pivotalDimension_isIntegral k p j.rep) links

variable {n : I → ℕ} (b : ∀ i, Basis (Fin (n i)) k (X i ⟶ Y i))
    (g : ∀ i, Fin (n i) → (Y i ⟶ X i))
    (dual : ∀ i f j, comparisonTrace k r.toBraidingTwist.toPivotal.iso (X i)
      (f ≫ g i j) = (b i).repr f j)
include dual

theorem MeridianExpansion.integral_edges :
    IsIntegral ℤ (δ ^ Fintype.card I *
      L (fun i ↦ ∑ j, bentRow p (g i j) ≫ bent (b i j))) := by
  simp_rw [fun i ↦ inverseTrace_projector k p (b i) (g i) (dual i)]
  exact h.integral_projectors X Y L links

/-- Supply the resolution used by the cycle argument directly from
the trace-dual bases at the residual slots and the link values. -/
theorem MeridianExpansion.resolved (c : CyclicContraction.Counts)
    (hc : c.off = Fintype.card I) :
    CyclicContraction.Resolved (IsIntegral ℤ) δ c
      (δ ^ c.double * L (fun i ↦ ∑ j, bentRow p (g i j) ≫ bent (b i j))) := by
  refine ⟨_, h.integral_edges X Y L links b g dual, ?_⟩
  rw [hc, mul_left_comm]

end Ribbon
end CatLib.Frobenius
