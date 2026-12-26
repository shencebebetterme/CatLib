/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:42:35 +08:00
-/
module

public import CatLib.FusionCategory.Witt.IntegralLagrangian
public import CatLib.FusionCategory.Grading.TwoPrimeReduction
public import CatLib.FusionCategory.Grading.SolvableSubquotients
public import CatLib.FusionCategory.Symmetric.TannakianSubcategory

/-! # Tannakian reduction for the categorical Burnside theorem (EGNO 9.15.9)

Trivializing a central Rep(G) on a Morita partner produces a faithful
G-grading by EGNO 9.13.1. The construction works for the whole Tannakian
subcategory. Its group is solvable by Burnside, so the extension theorem
allows the dimension induction to proceed directly on the neutral category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
local instance gradingCenterBraidedFusion : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- A nontrivial Tannakian subcategory of Z(C) gives a nontrivially
graded Morita partner, with no integrality or dimension hypothesis. -/
theorem exists_graded_partner_of_tannakian
    (tan : HasNontrivialTannakianSubcategory k (Center C)) :
    ∃ (M : FusionModel.{max u v,v,w} k) (G : Type w) (_ : Group G) (_ : Fintype G)
      (_ : Fintype (SimpleClass M.carrier)) (γ : FusionGrading k M.carrier G),
      1 < Nat.card G ∧ γ.IsFaithful ∧ HaveEquivalentCenters k C M.carrier := by
  obtain ⟨A, _, _, t, large, ⟨i⟩⟩ := tan
  obtain ⟨G, _, _, ⟨e⟩⟩ := (isTannakian_iff_exists_fdRep k A).mp t
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let : RigidCategory (FDRep k G) := FiniteGroupRepresentations.rigid k G
  have order : fusionGlobalFPDim (C := A) k = (Nat.card G : ℝ) :=
    (fusionGlobalFPDim_equivalence k e.equiv).trans (FiniteGroupRepresentations.globalFPDim k G)
  rw [order] at large
  let := i.ff.full
  let := i.ff.faithful
  let F := e.symm.equiv.functor ⋙ i.F
  obtain ⟨M, Z, sums⟩ := exists_partner_trivializing_representation F
  let := SimpleClass.fintype k M.carrier
  obtain ⟨γ, hf⟩ := CentralFiber.exists_grading (F ⋙ Z.equiv.functor) sums
  exact ⟨M, G, inferInstance, inferInstance, inferInstance, γ, by exact_mod_cast large,
    hf, HaveEquivalentCenters.ofLinear Z⟩

/-- The inductive step of EGNO 9.15.9 whenever the center contains a
nontrivial Tannakian subcategory. -/
theorem solvable_of_two_prime_tannakian {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p ^ a * q ^ b : ℕ) : ℝ))
    (tan : HasNontrivialTannakianSubcategory k (Center C))
    (ih : ∀ (D : Type (max u v)) [Category.{v} D] [FusionCategory k D] (i j : ℕ),
      p ^ i * q ^ j < p ^ a * q ^ b → fusionGlobalFPDim (C := D) k = ((p ^ i * q ^ j : ℕ) : ℝ) →
        IsSolvableFusion k D) : IsSolvableFusion k C := by
  obtain ⟨M, G, _, _, _, γ, large, hf, centers⟩ := exists_graded_partner_of_tannakian tan
  obtain ⟨e⟩ := centers.nonempty_linearBraidedEquivalence
  have size := (globalFPDim_of_center_equivalence k e.equiv).symm.trans dim
  exact centers.solvable (γ.solvable_of_two_prime hf hp hq size large ih)

end CatLib
