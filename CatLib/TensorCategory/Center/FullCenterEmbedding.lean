/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:46:05 +08:00
-/
module

public import CatLib.TensorCategory.Center.CanonicalAlgebraEmbedding
public import CatLib.TensorCategory.Module.FullCenterQuotient
public import CatLib.TensorCategory.Module.SimpleAlgebraQuotient

/-! # Embedding a transported canonical algebra into a full center

The regular module of the transported algebra corresponds to the
simple tensor unit. Thus a central algebra quotient of its underlying
algebra induces a monomorphism into the full center. This is the
embedding step of Ostrik–Utiralova, Theorem 5.13.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped MonObj
set_option backward.isDefEq.respectTransparency false

namespace RightModules
variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : C} [MonObj A] [MonObj B]

/-- A nonzero algebra map from a simple regular module is monic.
The target is viewed as a right module by restriction of scalars. -/
theorem mono_of_simple_regular [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
    [Simple (regular A)] (f : A ⟶ B) [IsMonHom f] (hf : f ≠ 0) : Mono f := by
  let g : regular A ⟶ (restrictScalars f).obj (regular B) := {
    f := f
    h := by
      change f ▷ A ≫ B ◁ f ≫ μ[B] = μ[A] ≫ f
      rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc] }
  have : Mono g := mono_of_nonzero_from_simple (fun h => hf (congrArg Monad.Algebra.Hom.f h))
  exact (rightModuleMonad A).forget.map_mono g

end RightModules

namespace CentralEnd
variable {k : Type*} [Field k] [IsAlgClosed k] {B C : Type*} [Category* B] [Category* C]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {I : B ⥤ Center B} (a : Center.forget B ⊣ I) (E : LinearBraidedEquivalence k (Center B) (Center C))

attribute [local instance] FusionCenter.centerRigid
local notation "𝓛" => transportedAlgebra a E
local notation "U" => Functor.obj (Functor.mapMon (Center.forget C)) (transportedAlgebra a E)
local instance : IsCommMonObj (𝓛).X := (E.equiv.functor.mapCommMon.obj
  (CommMon.mk (TensorFunctor.inducedUnitAlgebra a).X)).comm

/-- In the transported module category, the regular module is the image of the unit. -/
theorem simple_transported_regular : Simple (RightModules.regular (𝓛).X) := by
  let := finiteTensor k C
  let := finiteTensor k B
  let := RightModules.negativeMonoidal (𝓛).X
  let := transportedAlgebraModulesMonoidal a E
  let : Simple (𝟙_ B) := RingCategory.simpleUnit k
  let F := (transportedAlgebraModules a E).functor
  let : Simple (F.obj (𝟙_ B)) := simple_obj F (𝟙_ B)
  exact Simple.of_iso (Functor.Monoidal.εIso F)

/-- The underlying algebra has a nonzero quotient simple as a bimodule. -/
theorem exists_simple_transported_quotient :
    ∃ (A : Mon C) (p : U ⟶ A), Epi p.hom ∧ ¬ IsZero A.X ∧
      Simple ((Bimodule.toActionModules A A).obj (Bimod.regular A)) := by
  let := finiteTensor k C
  have := simple_transported_regular a E
  let V := (rightModuleMonad (𝓛).X).forget ⋙ Center.forget C
  apply Bimodule.exists_simple_quotient (LocallyFinite.finite_length (k := k))
  intro h
  apply Simple.not_isZero (RightModules.regular (𝓛).X)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply V.map_injective
  rw [V.map_id, V.map_zero]
  exact h.eq_zero_of_src _

variable {A : Mon C} (p : (Center.forget C).mapMon.obj (transportedAlgebra a E) ⟶ A) [Epi p.hom] (P : FullCenter A.X)

/-- The full-center lift of the algebra quotient. -/
def fullCenterMap : 𝓛 ⟶ Mon.mk P.obj :=
  letI : Epi ((𝓛).X.1 ◁ p.hom) := (tensorLeft _).map_epi p.hom
  let h := FullCenter.central_of_epi (L := (𝓛).X) p.hom
  { hom := P.lift p.hom h, isMonHom_hom := P.lift_isMonHom p.hom h }

theorem fullCenterMap_mono (nz : ¬ IsZero A.X) : Mono (fullCenterMap a E p P).hom := by
  let := finiteTensor k C
  have := simple_transported_regular a E
  apply RightModules.mono_of_simple_regular
  intro z
  have h : (Center.forget C).map (fullCenterMap a E p P).hom ≫ P.map = p.hom := P.fac _ _
  rw [z, Functor.map_zero, zero_comp] at h
  apply nz
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← cancel_epi p.hom, Category.comp_id, comp_zero]
  exact h.symm

end CentralEnd
end CatLib
