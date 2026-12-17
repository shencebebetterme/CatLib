/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:49:47 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.SuperReconstruction

/-! # Recognition of super-Tannakian fusion categories

Over `ℂ`, admitting a super fiber functor is equivalent to being linearly
braided equivalent to `Rep(G,u)` with `G` finite and `u` central of square one.
In the reverse direction, the action of `u` on the forgetful functor gives
precisely the parity needed for the Koszul symmetry.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe w u v

namespace Tannaka
variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] (L : C ⥤ FDRep k G) [L.Monoidal]

/-- Forget just the `G`-action and the finite-dimensionality proof. -/
abbrev underlying : C ⥤ ModuleCat.{w} k :=
  L ⋙ Action.forget (FGModuleCat k) G ⋙ (ModuleCat.isFG k).ι

/-- Acting by `u` gives a natural transformation of the underlying fiber functor. -/
def act (u : G) : underlying L ⟶ underlying L where
  app X := (Action.ρ (L.obj X) u).asHom.hom
  naturality _ _ f := by
    have e := congrArg InducedCategory.Hom.hom ((L.map f).comm u).symm
    exact e

instance act_monoidal (u : G) : NatTrans.IsMonoidal (act L u) where
  unit := congrArg InducedCategory.Hom.hom ((ε L).comm u).symm
  tensor X Y := congrArg InducedCategory.Hom.hom ((μ L X Y).comm u).symm

variable [RightRigidCategory C]

/-- The tensor automorphism `X ↦ ρ_{L(X)}(u)` of the vector-valued functor. -/
def actionAut (u : G) : TensorAut (underlying L) := asTensorAut (act L u)

theorem actionAut_square (u : G) (sq : u * u = 1) : actionAut L u * actionAut L u = 1 := by
  apply Aut.ext
  apply Iso.ext
  apply LaxMonoidalFunctor.hom_ext
  apply NatTrans.ext
  funext X
  have e : Action.ρ (L.obj X) u * Action.ρ (L.obj X) u = 1 := by rw [← map_mul, sq, map_one]
  exact congrArg (fun a => a.asHom.hom) e

end Tannaka

open Tannaka

/-- A symmetric category is super-Tannakian if it admits a faithful exact
tensor functor to finite super vector spaces preserving the Koszul symmetry. -/
def IsSuperTannakian (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [SymmetricCategory C] : Prop :=
  ∃ (F : C ⥤ ModuleCat.{w} k) (_ : F.Monoidal) (z : TensorAut F), IsSuperFiberFunctor F z

variable {C : Type u} [Category.{v} C]

/-- The forgetful functor of `Rep(G,u)`, pulled back along a braided equivalence,
is a super fiber functor with parity `u`. -/
theorem Tannaka.superFiberFunctor_of_rep {k : Type w} [Field k] [NeZero (2 : k)]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [SymmetricCategory C]
    (ss : ∀ X : C, IsFiniteSemisimple X) {G : Type w} [Group G]
    (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1)
    (E : letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
         LinearBraidedEquivalence k C (FDRep k G)) :
    letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
    IsSuperFiberFunctor (underlying E.equiv.functor) (actionAut E.equiv.functor u) := by
  let : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
  let F := underlying E.equiv.functor
  let (X : C) : Projective X := projective_of_semisimple ss X
  have ex := exact_of_all_projective F
  refine ⟨⟨inferInstance, inferInstance, ex.1, ex.2, fun X =>
    inferInstanceAs (FiniteDimensional k (E.equiv.functor.obj X))⟩,
    actionAut_square E.equiv.functor u sq, ?_⟩
  intro X Y
  exact congrArg (fun f => f.hom.hom)
    (Functor.LaxBraided.braided (F := E.equiv.functor) X Y)

/-- A braided equivalence to `Rep(G,u)` exhibits the source as super-Tannakian. -/
theorem isSuperTannakian_of_rep {k : Type w} [Field k] [NeZero (2 : k)]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [SymmetricCategory C]
    (ss : ∀ X : C, IsFiniteSemisimple X) {G : Type w} [Group G]
    (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1)
    (E : letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
         LinearBraidedEquivalence k C (FDRep k G)) : IsSuperTannakian k C := by
  let : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
  exact ⟨underlying E.equiv.functor, inferInstance, actionAut E.equiv.functor u,
    superFiberFunctor_of_rep ss u hu sq E⟩

/-- Super-Tannakian recognition over `ℂ` with the actual Koszul symmetry on `FDRep ℂ G`. -/
theorem isSuperTannakian_iff_exists_fdRep (C : Type u) [Category.{v} C]
    [FusionCategory ℂ C] [SymmetricCategory C] :
    IsSuperTannakian ℂ C ↔ ∃ (G : Type) (_ : Group G), Finite G ∧
      ∃ (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1),
        letI : BraidedCategory (FDRep ℂ G) := (representationSymmetry ℂ u hu sq).toBraidedCategory
        Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ G)) := by
  constructor
  · rintro ⟨F,_,z,h⟩
    obtain ⟨G,i,fin,_,u,hu,sq,_,E,_⟩ := h.reconstruct
    exact ⟨G,i,fin,u,hu,sq,⟨E⟩⟩
  · rintro ⟨G,i,_,u,hu,sq,⟨E⟩⟩
    exact isSuperTannakian_of_rep (IsMultifusionCategory.semisimple (k := ℂ)) u hu sq E

end CatLib
