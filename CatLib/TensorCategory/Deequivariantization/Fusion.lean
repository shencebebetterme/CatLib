/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:42:22 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CanonicalEmbedding
public import CatLib.TensorCategory.Condensation.Fusion
public import CatLib.Models.FiniteGroupRepresentations.FunctionInvariants
public import CatLib.TensorCategory.FiniteTensor

/-! # Fusion of de-equivariantization by a central Tannakian subcategory (EGNO 8.23.3) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false

namespace CentralMonObj
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (A : C) [MonObj A] [CentralMonObj A]

/-- The relative tensor category of modules over a separable algebra in the
center is rigid: each module splits off a free module, whose dual is free. -/
@[instance_reducible] def rigidOfSeparable (sep : IsSeparableAlgebraObject A) :
    RigidCategory (RightModules A) where
  rightDual M := by
    let F := (rightModuleMonad A).free
    let : HasRightDual (F.obj M.A) :=
      { rightDual := F.obj (M.Aᘁ), exact := mapExactPairing F M.A (M.Aᘁ) }
    exact RetractDuality.rightDual (RightModules.nonempty_freeRetract sep M).some
  leftDual M := by
    let F := (rightModuleMonad A).free
    let : HasLeftDual (F.obj M.A) :=
      { leftDual := F.obj (ᘁM.A), exact := mapExactPairing F (ᘁM.A) M.A }
    exact RetractDuality.leftDual (RightModules.nonempty_freeRetract sep M).some

/-- A connected separable algebra in the center gives a fusion category for
the central relative product even when the ambient category has no braiding. -/
@[instance_reducible] def fusionOfConnected (sep : IsSeparableAlgebraObject A)
    (connected : Module.finrank k (𝟙_ C ⟶ A) = 1) : FusionCategory k (RightModules A) := by
  let := monoidalPreadditive A
  let := monoidalLinear k A
  let := rigidOfSeparable k A sep
  let := RightModules.finiteAbelian_of_separable k A sep
  let I := 𝟙_ (RightModules A)
  have dim : Module.finrank k (End I) = 1 :=
    End.linearEquiv.finrank_eq.trans ((RightModules.regularEndLinearEquiv k A).finrank_eq.trans connected)
  let : FiniteDimensional k (End I) := FiniteDimensional.of_finrank_pos (by omega)
  let : Nontrivial (End I) := (Module.finrank_pos_iff (R := k)).mp (by omega)
  let : IsFusionCategory k (RightModules A) := {
    semisimple := RightModules.semisimple_of_fusion k sep
    unit_scalars := ⟨(algebraMap k (End I)).injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap k (End I))
        (by rw [Module.finrank_self, dim])).mp (algebraMap k (End I)).injective⟩ }
  exact FusionCategory.ofExisting k _

end CentralMonObj

namespace Deequivariantization
open FiniteGroupRepresentations
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C] [FusionCategory k C]

/-- Full faithfulness identifies functions invariant under translations
with the maps from the tensor unit to the image function algebra. -/
theorem functionAlgebra_connected (F : FDRep k G ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful] : Module.finrank k (𝟙_ C ⟶ (algebra F).X) = 1 := by
  let A := (functionAlgebra k G).X
  let u := Functor.Monoidal.εIso F
  let e := LinearEquiv.ofBijective (F.mapLinearMap k (X := 𝟙_ _) (Y := A))
    ⟨F.map_injective,F.map_surjective⟩
  exact (Linear.homCongr k u (Iso.refl (F.obj A))).finrank_eq.trans
    (e.symm.finrank_eq.trans ((functionUnitEquiv k G).finrank_eq.trans (Module.finrank_self k)))

/-- A fully faithful tensor embedding in a fusion category forces the group
order to be invertible, without assuming characteristic zero. -/
theorem card_ne_zero_of_fullyFaithful (F : FDRep k G ⥤ C) [F.Monoidal] [F.Additive]
    [F.Full] [F.Faithful] : (Fintype.card G : k) ≠ 0 := by
  let f := constant k G
  have nz : f ≠ 0 := by
    intro e
    have bad := congrArg (fun t => t.hom.hom.hom (1 : k) (1 : G)) e
    exact one_ne_zero (show (1 : k) = 0 from bad)
  let U := F.obj (𝟙_ (FDRep k G))
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple U := Simple.of_iso (Functor.Monoidal.εIso F).symm
  let : Mono (F.map f) := mono_of_nonzero_from_simple (fun z => nz (F.map_injective (z.trans (F.map_zero _ _).symm)))
  let := projective_of_semisimple (IsMultifusionCategory.semisimple (C := C) (k := k)) U
  let := injective_of_projective U
  let p := F.preimage (Injective.factorThru (𝟙 U) (F.map f))
  apply card_ne_zero_of_constant_split k G p
  apply F.map_injective
  rw [F.map_comp, F.map_id]
  change F.map f ≫ F.map (F.preimage _) = _
  rw [F.map_preimage, Injective.comp_factorThru]

variable (J : FDRep k G ⥤ Center C) [J.Braided] [J.Additive] [J.Linear k]
    [(J ⋙ Center.forget C).Full] [(J ⋙ Center.forget C).Faithful]

/-- The module category recovered by central descent carries a fusion
structure with precisely the central relative tensor from the given lift. -/
@[instance_reducible] def moduleFusion : FusionCategory k (Modules (J ⋙ Center.forget C)) := by
  let F := J ⋙ Center.forget C
  let := centralStructure J
  exact CentralMonObj.fusionOfConnected k (algebra F).X
    ((functionAlgebra_separable k G).map F _) (functionAlgebra_connected F)

omit [J.Linear k] in
/-- The free-module equivalence with the G-equivariantization is monoidal
under the book's fully faithful hypothesis alone. -/
theorem exists_monoidal_recovery :
    letI := moduleTensor J
    letI := action (J ⋙ Center.forget C)
    letI := tensorAction J
    ∃ e : C ≌ Equivariant (J ⋙ Center.forget C), Nonempty e.functor.Monoidal := by
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful (J ⋙ Center.forget C)⟩
  exact ⟨centralRecovery J, ⟨centralRecoveryMonoidal J⟩⟩

end Deequivariantization
end CatLib
