/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:51:08 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.CStarModules
public import CatLib.TensorCategory.Condensation.DaggerRetracts
public import CatLib.CategoryTheory.Dagger.OrthogonalSplitting
public import CatLib.CategoryTheory.SplitMonadAlgebra

/-! # Unitarization of Q-system modules

Every algebraic module over a normalized Q-system is isomorphic to a dagger
module. Split its separability idempotent on a free module, replace it by
the orthogonal projection with the same range, then split that projection
isometrically on the carrier. The isomorphism preserves locality.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- Two splittings with the same image are isomorphic: the comparison is
`r₂ i₁` when the projectors satisfy `p₁p₂ = p₂` and `p₂p₁ = p₁`. -/
def isoOfRetractsSameImage {C : Type*} [Category* C] {X Y N : C} (s : Retract X N) (t : Retract Y N)
    (st : (s.r ≫ s.i) ≫ (t.r ≫ t.i) = s.r ≫ s.i)
    (ts : (t.r ≫ t.i) ≫ (s.r ≫ s.i) = t.r ≫ t.i) : X ≅ Y := by
  have restrict {X Y N : C} (s : Retract X N) (t : Retract Y N)
      (eq : (s.r ≫ s.i) ≫ (t.r ≫ t.i) = s.r ≫ s.i) :
      (s.i ≫ t.r) ≫ (t.i ≫ s.r) = 𝟙 X := by
    have w := s.i ≫= eq =≫ s.r
    simpa only [← Category.assoc, s.retract, Category.id_comp] using w
  exact ⟨s.i ≫ t.r, t.i ≫ s.r, restrict s t st, restrict t s ts⟩

namespace IsNormalizedQSystem
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [UnitaryMonoidalCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [IsIdempotentComplete C]
  {A : C} [MonObj A] (h : IsNormalizedQSystem A)

/-- Every right module is isomorphic to a dagger module over the same algebra.
This holds in any Hom-finite idempotent-complete monoidal C*-category. -/
instance daggerInclusionIsEquivalence : h.daggerModule.ι.IsEquivalence where
  essSurj := ⟨fun M => by
    let N : h.daggerModule.FullSubcategory := ⟨(rightModuleMonad A).free.obj M.A, h.daggerModule_free M.A⟩
    let s : Retract M N.obj := (rightModuleSeparation _ h.frobenius h.special).freeRetract M
    let := h.moduleCStar
    let := CStarCategory.endAlgebra N
    let e : End N := End.of (ObjectProperty.homMk (s.r ≫ s.i))
    have idem : e * e = e := End.ext (ObjectProperty.hom_ext _ (by
      change (s.r ≫ s.i) ≫ s.r ≫ s.i = s.r ≫ s.i
      simp [Category.assoc, reassoc_of% s.retract]))
    obtain ⟨p, ⟨pp, sa⟩, ep, pe⟩ := exists_projection_of_idempotent idem
    let P := p.asHom.hom
    have ip : P.f ≫ P.f = P.f := congrArg (fun z : End N => z.asHom.hom.f) pp
    have hp : dagger P.f = P.f := congrArg (fun z : End N => z.asHom.hom.f) sa
    obtain ⟨Y, j, jr, rj⟩ := CStarCategory.exists_orthogonal_splitting P.f ip hp
    let t := MonadAlgebras.splitRetract P j (dagger j) jr rj
    have dt := h.daggerModule_of_retract N.property t (by rfl)
    have proj : t.r ≫ t.i = P := Monad.Algebra.Hom.ext rj
    exact ⟨⟨_, dt⟩, ⟨(isoOfRetractsSameImage s t
      (by rw [proj]; exact congrArg (fun z : End N => z.asHom.hom) pe)
      (by rw [proj]; exact congrArg (fun z : End N => z.asHom.hom) ep)).symm⟩⟩⟩

/-- The forgetful equivalence realizes the algebraic module category `C_A`
by the C*-category of dagger-compatible modules. -/
def daggerEquivalence : h.daggerModule.FullSubcategory ≌ RightModules A := h.daggerModule.ι.asEquivalence

variable [BraidedCategory C]

/-- On local modules the same equivalence sends each local dagger module
to its underlying local algebraic module. -/
def localDaggerEquivalence : h.localDaggerModules.FullSubcategory ≌ LocalModules A := by
  let F : h.localDaggerModules.FullSubcategory ⥤ LocalModules A := {
    obj M := ⟨M.obj.obj, M.property⟩
    map f := ObjectProperty.homMk f.hom.hom }
  let : F.Faithful := ⟨fun {X Y a b} eq =>
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (congrArg ((IsLocalModule A).ι.map) eq))⟩
  let : F.Full := ⟨fun f => ⟨ObjectProperty.homMk (ObjectProperty.homMk f.hom), rfl⟩⟩
  let : F.EssSurj := ⟨fun M => by
    let P := h.daggerModule.ι.objPreimage M.obj
    let e := h.daggerModule.ι.objObjPreimageIso M.obj
    let : IsIso e.hom.f := (rightModuleMonad A).forget.map_isIso e.hom
    exact ⟨⟨P, isLocalModule_of_mono e.hom M.property⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩
  let : F.IsEquivalence := {}
  exact F.asEquivalence

end IsNormalizedQSystem
end CatLib
