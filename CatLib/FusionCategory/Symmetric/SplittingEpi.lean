/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:49:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PrescribedPoint
public import CatLib.FusionCategory.Symmetric.SplittingTarget

/-! # Splitting epimorphisms onto the tensor unit

Deligne, *Catégories tensorielles*, §2.10. A form on the dual of the source,
normalized on the transposed point, gives a section over a nonzero algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
open scoped MonObj
section
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {X : C} [HasRightDual X] (p : X ⟶ 𝟙_ C)

/-- Transposition takes an epimorphism onto the unit to a monomorphism.
Only its source needs to be dualizable. -/
theorem mono_dual_point [MonoidalClosed C] [Epi p] : Mono (rightAdjointMate p) := by
  constructor
  intro W a b h
  apply (cancel_epi (ρ_ W).hom).mp
  have : Epi (W ◁ p) := inferInstanceAs (Epi ((tensorLeft W).map p))
  apply (cancel_epi (W ◁ p)).mp
  have eq := congrArg (fun g => g ▷ X ≫ ε_ X (Xᘁ)) h
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc] at eq
  change W ◁ p ≫ a ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom =
    W ◁ p ≫ b ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom at eq
  simpa only [rightUnitor_naturality] using eq

/-- The free module section corresponding to a normalized form on the dual. -/
theorem split_free_of_dual_point {B : C} [MonObj B] (v : (Xᘁ : C) ⟶ B)
    (h : pᘁ ≫ v = η[B]) :
    IsSplitEpi ((rightModuleMonad B).free.map p) := by
  let adj := (rightModuleMonad B).adj
  let s := η_ X (Xᘁ) ≫ X ◁ v
  refine IsSplitEpi.mk' ⟨(adj.homEquiv _ _).symm s, ?_⟩
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  have eq := coevaluation_comp_rightAdjointMate p
  change (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ pᘁ = η_ X (Xᘁ) ≫ p ▷ (Xᘁ) at eq
  change (η_ X (Xᘁ) ≫ X ◁ v) ≫ p ▷ B = ((rightModuleMonad B).adj.homEquiv _ _) (𝟙 _)
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  change _ = ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ η[B]) ≫ 𝟙 _
  rw [Category.assoc, whisker_exchange, ← Category.assoc, ← eq, Category.assoc,
    ← whiskerLeft_comp, h, Category.comp_id]

end

namespace SplittingTarget
variable {k : Type w} [Field k] [CharZero k] {C : SplittingTarget.{v,u} k}
    {X : C.obj} [HasRightDual X]

/-- A single scalar extension suffices for an epimorphism onto the unit. -/
theorem split_unit_epi (p : X ⟶ 𝟙_ C.obj) [Epi p] :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D), IsSplitEpi (e.F.map p) := by
  have : HasLimits C.obj := hasLimits_of_hasColimits_of_hasSeparator
  have := hasLimitsOfSizeShrink.{0,0} C.obj
  have := hasColimitsOfSizeShrink.{0,0} C.obj
  let : HasRightDual (Xᘁ : C.obj) := BraidedCategory.hasRightDualOfHasLeftDual
  have := mono_dual_point p
  obtain ⟨B,m,c,v,nz,h⟩ := exists_point_algebra k C.nonzero (rightAdjointMate p)
  have := split_free_of_dual_point p v h
  refine ⟨C.modules B nz, C.extendScalars B nz, ?_⟩
  change IsSplitEpi ((LocalModules.symmetricFree B).map p)
  let q := (rightModuleMonad B).free.map p
  exact IsSplitEpi.mk' ⟨ObjectProperty.homMk (section_ q),
    ObjectProperty.hom_ext _ (IsSplitEpi.id q)⟩

end SplittingTarget

section
variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A lift of coevaluation is the transpose of a section. -/
theorem splitEpi_of_lift_coevaluation {Y Z T : C} [ExactPairing Z T] (p : Y ⟶ Z)
    (s : 𝟙_ C ⟶ Y ⊗ T) (h : s ≫ p ▷ T = η_ Z T) : IsSplitEpi p := by
  let u := (tensorRightHomEquiv (𝟙_ C) Z T Y).symm s
  have eq : u ≫ p = (λ_ Z).hom := by
    apply (tensorRightHomEquiv (𝟙_ C) Z T Z).injective
    rw [tensorRightHomEquiv_naturality, show tensorRightHomEquiv _ _ _ _ u = s from
      Equiv.apply_symm_apply _ _, h]
    simp [tensorRightHomEquiv, unitors_equal]
  exact IsSplitEpi.mk' ⟨(λ_ Z).inv ≫ u, by rw [Category.assoc, eq, Iso.inv_hom_id]⟩

/-- A commuting square with one side the coevaluation is enough. In
particular, the functor need not preserve the original pullback. -/
theorem splitEpi_map_of_square (F : C ⥤ D) [F.Monoidal] {P Y Z T : C} [ExactPairing Z T]
    (p : Y ⟶ Z) (l : P ⟶ Y ⊗ T) (q : P ⟶ 𝟙_ C)
    (h : l ≫ p ▷ T = q ≫ η_ Z T) [IsSplitEpi (F.map q)] : IsSplitEpi (F.map p) := by
  let := mapExactPairing F Z T
  apply splitEpi_of_lift_coevaluation (T := F.obj T) (F.map p)
    (ε F ≫ section_ (F.map q) ≫ F.map l ≫ δ F Y T)
  change _ = ε F ≫ F.map (η_ Z T) ≫ δ F Z T
  rw [Category.assoc, Category.assoc, Category.assoc, δ_natural_left,
    ← F.map_comp_assoc, h, F.map_comp, Category.assoc, IsSplitEpi.id_assoc]

end

namespace SplittingTarget
open Functor.Monoidal
variable {k : Type w} [Field k] [CharZero k] {C : SplittingTarget.{v,u} k}
    {A : Type*} [Category* A] [MonoidalCategory A] [Abelian A] [RigidCategory A]
    (J : A ⥤ C.obj) [J.Monoidal] [J.PreservesEpimorphisms]

/-- Deligne §2.10. Pull back an epimorphism tensored with a dual along
the coevaluation in the rigid source. The pullback object is dualizable
there, so its image admits the preceding construction. -/
theorem split_epi {Y Z : A} (p : Y ⟶ Z) [Epi p] :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D), IsSplitEpi ((J ⋙ e.F).map p) := by
  let T := (Zᘁ : A)
  let := (tensorRightAdjunction T (Tᘁ)).isLeftAdjoint
  have : Epi (p ▷ T) := inferInstanceAs (Epi ((tensorRight T).map p))
  let P := pullback (p ▷ T) (η_ Z T)
  let q : P ⟶ 𝟙_ A := pullback.snd _ _
  let l : P ⟶ Y ⊗ T := pullback.fst _ _
  have : Epi q := by unfold q; infer_instance
  let : HasRightDual (J.obj P) :=
    { rightDual := J.obj (Pᘁ), exact := mapExactPairing J P (Pᘁ) }
  let r := J.map q ≫ (εIso J).inv
  obtain ⟨D,e,h⟩ := split_unit_epi (C := C) r
  have : IsSplitEpi ((J ⋙ e.F).map q) := by
    change IsSplitEpi (e.F.map (J.map q))
    rw [show J.map q = r ≫ (εIso J).hom by simp [r], Functor.map_comp]
    infer_instance
  exact ⟨D,e,splitEpi_map_of_square (J ⋙ e.F) p l q pullback.condition⟩

/-- A single extension splits the images of a finite family of epimorphisms. -/
theorem split_epi_finset {ι : Type*} {Y Z : ι → A} (p : ∀ i, Y i ⟶ Z i)
    [∀ i, Epi (p i)] (s : Finset ι) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D),
      ∀ i ∈ s, IsSplitEpi ((J ⋙ e.F).map (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C,identity C,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨D,e,h⟩ := ih
    obtain ⟨E,f,split⟩ := split_epi (C := D) (J ⋙ e.F) (p i)
    refine ⟨E,e.comp f,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact split
    have := h j hjs
    exact inferInstanceAs (IsSplitEpi (f.F.map ((J ⋙ e.F).map (p j))))

end SplittingTarget
end CatLib
