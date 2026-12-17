/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:51:47 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.MonodromyAction
public import CatLib.TensorCategory.Crossed.ModuleGaloisIso

/-! # Twisted-local degrees from the Galois isomorphism (EGNO 8.24.3)

Evaluate the monodromy in (8.109) on the function algebra. The Galois
decomposition splits off the translations one at a time. Each component
of the resulting action is an endomorphism of the original right module.
At least one component is nonzero, so for a simple module it is invertible.
It then identifies the monodromy action with the corresponding translation.
This argument needs neither a choice of fibre functor nor a splitting field.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false

variable {C G : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
    [RigidCategory C] [BraidedCategory C] [Group G] [Finite G]
    (A : Mon C) [IsCommMonObj A.X] (ρ : G →* End A) [IsIso (canonicalMap A ρ)]
    (sep : IsSeparableAlgebraObject A.X) (M : RightModules A.X)

local notation "ι" => chargeInclusion A ρ sep M
local notation "π" => chargeProjection A ρ M
local notation "d" => (RightModuleObject.act (monodromyAction A M))

/-- Each summand respects the original action, carried by the first tensor factor. -/
theorem chargeInclusion_firstAction (g : G) :
    ι g ▷ A.X ≫ firstAction A M = M.a ≫ ι g := by
  apply chargeProjection_ext A ρ sep M
  intro h
  have commute : firstAction A M ≫ π h = π h ▷ A.X ≫ M.a :=
    firstAction_twist A M (actHom A ρ h⁻¹)
  rw [Category.assoc, Category.assoc, commute, ← comp_whiskerRight_assoc]
  by_cases ne : g = h
  · subst h
    rw [chargeInclusion_projection, id_whiskerRight, Category.id_comp, Category.comp_id]
  · rw [chargeInclusion_projection_ne A ρ sep M ne, MonoidalPreadditive.zero_whiskerRight,
      zero_comp, comp_zero]

omit [BraidedCategory C] [IsCommMonObj A.X] in
/-- The second action on each summand is the twist by the corresponding group element. -/
theorem chargeInclusion_secondAction (g : G) :
    ι g ▷ A.X ≫ (α_ M.A A.X A.X).hom ≫ M.A ◁ μ[A.X] = π g ≫ ι g := by
  apply chargeProjection_ext A ρ sep M
  intro h
  have assoc : M.A ◁ μ[A.X] ≫ π h = (α_ M.A A.X A.X).inv ≫ π h ▷ A.X ≫ π h :=
    ((twist A ρ h).obj M).action.assoc
  rw [Category.assoc, Category.assoc, Category.assoc, assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc]
  by_cases ne : g = h
  · subst h
    rw [chargeInclusion_projection, id_whiskerRight, Category.id_comp, Category.comp_id]
  · rw [chargeInclusion_projection_ne A ρ sep M ne, MonoidalPreadditive.zero_whiskerRight,
      zero_comp, comp_zero]

/-- The `g`-component of monodromy intertwines the original module structure. -/
def chargeEnd (g : G) : M ⟶ M where
  f := ι g ≫ d
  h := by
    change (ι g ≫ d) ▷ A.X ≫ M.a = M.a ≫ ι g ≫ d
    rw [comp_whiskerRight, Category.assoc]
    have hm : firstAction A M ≫ d = d ▷ A.X ≫ M.a := firstAction_monodromy A M
    rw [← hm, ← Category.assoc, chargeInclusion_firstAction, Category.assoc]

/-- The same endomorphism intertwines the twisted and monodromy actions. -/
theorem chargeEnd_intertwines (g : G) :
    π g ≫ (chargeEnd A ρ sep M g).f = d ≫ (chargeEnd A ρ sep M g).f := by
  rw [← monodromyAction_natural]
  change π g ≫ ι g ≫ d = (ι g ≫ d) ▷ A.X ≫ d
  rw [← Category.assoc, ← chargeInclusion_secondAction, Category.assoc, Category.assoc,
    (monodromyAction A M).assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc]

variable [Simple M]

/-- At least one component of monodromy acts nontrivially on a simple module. -/
theorem exists_chargeEnd_ne_zero : ∃ g : G, chargeEnd A ρ sep M g ≠ 0 := by
  by_contra! h
  have dz : d = 0 := by
    apply chargeInclusion_ext A ρ sep M
    intro g
    rw [comp_zero]
    exact congrArg Monad.Algebra.Hom.f (h g)
  apply id_nonzero M
  apply (rightModuleMonad A.X).forget.map_injective
  rw [Functor.map_zero, CategoryTheory.Functor.map_id]
  have eq := (monodromyAction A M).unit
  rw [dz, comp_zero] at eq
  exact (cancel_epi (ρ_ M.A).hom).mp (by rw [← eq, zero_comp, zero_comp])

include sep in
/-- For every simple module the twisted-local degree exists and is unique.
The index convention is the inverse in the twist of the right module. -/
theorem existsUnique_twistedLocal : ∃! g : G, IsTwistedLocal A ρ g M := by
  obtain ⟨g,nz⟩ := exists_chargeEnd_ne_zero A ρ sep M
  have := isIso_of_hom_simple nz
  have : IsIso (chargeEnd A ρ sep M g).f :=
    inferInstanceAs (IsIso ((rightModuleMonad A.X).forget.map (chargeEnd A ρ sep M g)))
  have hg : π g = d := (cancel_mono _).mp (chargeEnd_intertwines A ρ sep M g)
  have hgd : (doubleBraiding M.A A.X).hom ≫ M.a = π g := by
    rw [hg]
    exact Category.assoc _ _ _
  refine ⟨g, hgd, ?_⟩
  intro h hh
  by_contra ne
  have eq : π h = π g := hh.symm.trans hgd
  have z : 𝟙 M.A = 0 := by
    rw [← chargeInclusion_projection A ρ sep M h, eq, chargeInclusion_projection_ne A ρ sep M ne]
  exact id_nonzero M ((rightModuleMonad A.X).forget.map_injective
    (by rw [Functor.map_zero, CategoryTheory.Functor.map_id]; exact z))

end CatLib.GaloisAlgebra
