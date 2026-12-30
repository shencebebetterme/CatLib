/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:17:43 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PointedCrossing
public import CatLib.FusionCategory.Pointed.CyclicSymmetry
public import CatLib.TensorCategory.Deequivariantization.PrimeQuotient
public import CatLib.TensorCategory.Deequivariantization.ModuleSymmetry

/-! # Uniqueness of a symmetry detected by an odd prime quotient

Diagonal support fixes the central structure on the regular algebra.
Thus all symmetries descend to the very same tensor quotient, where
they agree by cyclicity and odd order. The free functor is faithful,
so the original crossings agree as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory FusionCenter FiniteGroupRepresentations
open Functor.LaxMonoidal
open scoped CentralMonObj
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {H : Type} [Group H] [Fintype H] {q n : ℕ}
    {e : Fin n ≃ SimpleClass C} {t : FusionTable n} (a : t.DiagonalSupport)
    (h : categoryTable ℂ e = t) (prime : q.Prime) (odd : Odd q)
    (dim : fusionGlobalFPDim (C:=C) ℂ = (Nat.card H : ℝ) * q)
    (pt : IsPointedTensorCategory (C:=FDRep ℂ H))
    (J : FDRep ℂ H ⥤ Center C) [J.Braided] [J.Additive] [J.Linear ℂ]
    [(J ⋙ Center.forget C).Full] [(J ⋙ Center.forget C).Faithful]
include a h prime odd dim pt J

theorem symmetry_unique_of_prime_quotient (b c : SymmetricCategory C) :
    b.toBraidedCategory = c.toBraidedCategory := by
  let hc : Limits.HasCoequalizers C := Abelian.hasCoequalizers
  let hl : ∀ X : C, Limits.PreservesColimitsOfSize.{0,0} (tensorLeft X) := fun _ => inferInstance
  let hr : ∀ X : C, Limits.PreservesColimitsOfSize.{0,0} (tensorRight X) := fun _ => inferInstance
  let U := J ⋙ Center.forget C
  let A := algebra U
  let D := Modules U
  let := moduleFusion J
  let := moduleTensor J
  let := action U
  let := tensorAction J
  let := centralStructure J
  obtain ⟨pointed,card,_⟩ := pointed_modules_of_prime_index prime dim J
  let := PointedFusionCategory.ofExisting ℂ D pointed
  let : Fact q.Prime := ⟨prime⟩
  let : IsCyclic (Skeleton D)ˣ := isCyclic_of_prime_card card
  let : NeZero (Fintype.card H : ℂ) := ⟨by exact_mod_cast Fintype.card_ne_zero⟩
  let : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure ℂ H
  let F := (rightModuleMonad A.X).free
  let : F.Faithful := inferInstanceAs
    (((centralRecovery J).functor ⋙ EquivariantObject.forget H D).Faithful)
  have lift (s : SymmetricCategory C) :
      ∃ w : SymmetricCategory D, ∀ X Y : C,
        μ F X Y ≫ F.map (s.braiding X Y).hom =
        (w.braiding (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
    let := s
    exact @CentralMonObj.descend_symmetry C _ _ s A hc hl hr (centralStructure J)
      (a.pointed_crossing h pt J (functionAlgebra ℂ H).X)
  obtain ⟨u,eu⟩ := lift b
  obtain ⟨v,ev⟩ := lift c
  have same := PointedBraiding.symmetry_unique ℂ (D := D) (card.symm ▸ odd) u v
  have eq : b.braiding = c.braiding := by
    funext X Y
    apply Iso.ext
    apply F.map_injective
    apply (cancel_epi (μ F X Y)).mp
    have e : u.braiding = v.braiding :=
      congrArg (fun z : BraidedCategory D => z.braiding) same
    rw [eu,ev,e]
  generalize b.toBraidedCategory = b', c.toBraidedCategory = c' at eq ⊢
  cases b'
  cases c'
  congr

/-- If all braidings are symmetries the prescribed tensor category
admits at most one braiding, even before dividing by autoequivalences. -/
theorem braiding_unique_of_prime_quotient
    (sym : ∀ [BraidedCategory C] (X Y : C), Centralizes X Y) :
    Subsingleton (BraidedCategory C) := by
  refine ⟨fun b c => ?_⟩
  let b' : SymmetricCategory C := { b with symmetry := @sym b }
  let c' : SymmetricCategory C := { c with symmetry := @sym c }
  exact symmetry_unique_of_prime_quotient a h prime odd dim pt J b' c'

end CatLib.Deequivariantization
