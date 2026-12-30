/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:42:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimpleQuotient
public import CatLib.FusionCategory.Frobenius.StableIdeal
public import CatLib.FusionCategory.AlgebraModuleSemisimplicity
public import CatLib.FusionCategory.Center.Semisimplicity
public import CatLib.TensorCategory.Module.RegularModuleHom
public import CatLib.TensorCategory.Module.AlgebraTensor

/-!
# A connected étale quotient

For Lemma 2.4 in §2.2 of Hexagon 2612.01644v2, transport the unit through a quotient
simple as a right ideal. Simplicity of the regular module gives
connectedness by Schur's lemma. The stable radical vanishes on the
regular target, so in characteristic zero the quotient is separable.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits MonObj RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (A : C) [MonObj A]

namespace SimpleQuotient
variable {X : C} (u : X ⊗ X ⟶ X) (q : A ⟶ X) [Epi q]

/-- An associative quotient multiplication has the image of the original
unit as its unit. -/
@[instance_reducible] def monObj
    (hu : u ▷ X ≫ u = (α_ X X X).hom ≫ X ◁ u ≫ u)
    (hq : (q ⊗ₘ q) ≫ u = μ[A] ≫ q) : MonObj X where
  one := η[A] ≫ q
  mul := u
  one_mul := by
    let : Epi ((𝟙_ C) ◁ q) := (tensorLeft (𝟙_ C)).map_epi q
    apply (cancel_epi ((𝟙_ C) ◁ q)).mp
    rw [← tensorHom_def'_assoc, ← whiskerRight_comp_tensorHom_assoc, hq,
      MonObj.one_mul_assoc, leftUnitor_naturality]
  mul_one := by
    let : Epi (q ▷ (𝟙_ C)) := (tensorRight (𝟙_ C)).map_epi q
    apply (cancel_epi (q ▷ (𝟙_ C))).mp
    rw [← tensorHom_def_assoc, ← whiskerLeft_comp_tensorHom_assoc, hq,
      MonObj.mul_one_assoc, rightUnitor_naturality]
  mul_assoc := hu

/-- Submodules of the regular module are precisely right ideals. -/
theorem regular_simple (hn : 𝟙 A ≠ 0)
    (simple : ∀ {Y} (j : Y ⟶ A) [Mono j], j ≠ 0 →
      (∃ a : Y ⊗ A ⟶ Y, a ≫ j = j ▷ A ≫ μ[A]) → Epi j) :
    Simple (regular A) := by
  let F := (rightModuleMonad A).forget
  constructor
  intro T g mono
  have hg : Mono g.f := F.map_mono g
  constructor
  · intro iso hz
    have eq := (IsIso.inv_hom_id g).symm.trans
      ((congrArg (fun f ↦ inv g ≫ f) hz).trans comp_zero)
    exact hn (congrArg (fun f : regular A ⟶ regular A ↦ f.f) eq)
  · intro h
    have ng : g.f ≠ 0 := fun hz ↦ h (Monad.Algebra.Hom.ext hz)
    let : Epi g.f := simple g.f ng ⟨T.a, (RightModules.hom_comm A g).symm⟩
    let : IsIso (F.map g) := isIso_of_mono_of_epi g.f
    exact isIso_of_reflects_iso g F

end SimpleQuotient

section Braided
variable [BraidedCategory C] [IsCommMonObj A]

/-- Every nonzero braided commutative algebra has a quotient with simple
regular module. The quotient map preserves multiplication and unit. -/
theorem exists_simple_regular_quotient (hn : 𝟙 A ≠ 0) :
    ∃ (E : Mon C) (q : A ⟶ E.X), Epi q ∧ IsMonHom q ∧ IsCommMonObj E.X ∧
      Simple (regular E.X) := by
  let : Epi μ[A] := epi_of_epi_fac (MonObj.one_mul A)
  obtain ⟨X, u, q, ep, hq, nz, _, assoc, braid, simple⟩ :=
    exists_simple_quotient_map k μ[A] hn (MonObj.mul_assoc A) (IsCommMonObj.mul_comm A)
  let := SimpleQuotient.monObj k A u q assoc hq
  exact ⟨⟨X⟩, q, ep, ⟨rfl, hq.symm⟩, ⟨braid⟩,
    SimpleQuotient.regular_simple k X nz simple⟩

end Braided

omit [MonObj A] in
/-- Connectedness also descends to any nonzero unital quotient over an
arbitrary field. Projectivity of the quotient splits the map of objects. -/
theorem connected_of_epi {B : C} [MonObj B] (q : A ⟶ B) [Epi q] (hn : 𝟙 B ≠ 0)
    (hc : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    Module.finrank k (𝟙_ C ⟶ B) = 1 := by
  let := FusionCategory.projective k B
  let i := Projective.factorThru (𝟙 B) q
  have hi : i ≫ q = 𝟙 B := Projective.factorThru_comp _ _
  have inj : Function.Injective (Linear.rightComp k (𝟙_ C) i) := by
    intro f g h
    change f ≫ i = g ≫ i at h
    simpa only [Category.assoc, hi, Category.comp_id] using congrArg (· ≫ q) h
  refine le_antisymm ((LinearMap.finrank_le_finrank_of_injective inj).trans_eq hc) ?_
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨η[B], fun hz ↦ hn ?_⟩
  rw [← (λ_ B).inv_hom_id, ← MonObj.one_mul B, hz]
  simp

variable [IsAlgClosed k]

export RightModules (connected_of_simple_regular)

theorem exists_connected_quotient [BraidedCategory C] [IsCommMonObj A]
    (hn : 𝟙 A ≠ 0) :
    ∃ (E : Mon C) (q : A ⟶ E.X), Epi q ∧ IsMonHom q ∧ IsCommMonObj E.X ∧
      Simple (regular E.X) ∧ Module.finrank k (𝟙_ C ⟶ E.X) = 1 := by
  obtain ⟨E, q, ep, mon, comm, simple⟩ := exists_simple_regular_quotient k A hn
  exact ⟨E, q, ep, mon, comm, simple, connected_of_simple_regular k E.X⟩

/-- No stable radical morphism can surject onto a nonzero regular module.
When it is simple this gives injectivity of every module. -/
theorem semisimple_of_simple_regular [Simple (regular A)] (I : RightModules A) :
    IsFiniteSemisimple I := by
  have fin := RightModules.finiteAbelian_of_preservesFiniteColimits k A
  refine FusionCenter.semisimple_of_injectives
    (injective_of_stable_regular k ?_) (fin.toLocallyFinite.finite_length I)
  intro T f h
  by_contra ne
  let : Epi f := epi_of_nonzero_to_simple ne
  exact Simple.not_isZero (regular A) (h.isZero_of_epi (fin.toLocallyFinite.finite_length _))

variable [CharZero k]

theorem separable_of_simple_regular [Simple (regular A)] : IsSeparableAlgebraObject A :=
  (RightModules.separable_iff_semisimple k ⟨A⟩).mpr (semisimple_of_simple_regular k A)

/-- A fusion-category algebra in characteristic zero has simple regular
module precisely when it is separable and connected. -/
theorem simple_regular_iff_separable_connected :
    Simple (regular A) ↔ IsSeparableAlgebraObject A ∧ Module.finrank k (𝟙_ C ⟶ A) = 1 := by
  refine ⟨fun _ => ⟨separable_of_simple_regular k A,connected_of_simple_regular k A⟩,?_⟩
  exact fun ⟨s,h⟩ => simple_regular_of_finrank_one k A (semisimple_of_fusion k s _) h

/-- The connected étale quotient used in the finite algebra step of Lemma 2.4. -/
theorem exists_etale_quotient [BraidedCategory C] [IsCommMonObj A]
    (hn : 𝟙 A ≠ 0) :
    ∃ (E : Mon C) (q : A ⟶ E.X), Epi q ∧ IsMonHom q ∧ IsConnectedEtaleAlgebraObject k E.X := by
  obtain ⟨E, q, ep, mon, comm, _, dim⟩ := exists_connected_quotient k A hn
  exact ⟨E, q, ep, mon, ⟨comm, separable_of_simple_regular k E.X⟩, dim⟩

end CatLib.Frobenius
