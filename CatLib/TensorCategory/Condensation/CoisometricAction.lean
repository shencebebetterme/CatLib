/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:48:07 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.DaggerRetracts
public import CatLib.TensorCategory.Condensation.UnitaryMultiplication
public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import CatLib.CategoryTheory.Dagger.Positive

/-! # Coisometric actions and the dagger Frobenius law

Compressing an endomorphism with the action of a right module is
idempotent if the multiplication is a coisometry. It detects vanishing
of adjoint squares by unitality. Applied to the defect of an intertwiner
this gives the Frobenius law without an additional compatibility test.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory MonObj UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
    [UnitaryMonoidalCategory C] {A : C} [MonObj A]

namespace RightModules

def compress (M : RightModules A) (x : M.A ⟶ M.A) : M.A ⟶ M.A :=
  dagger M.a ≫ x ▷ A ≫ M.a

theorem compress_compress (co : IsCoisometry μ[A]) (M : RightModules A) (x : M.A ⟶ M.A) :
    M.compress (M.compress x) = M.compress x := by
  have a : M.a ▷ A ≫ M.a = (α_ M.A A A).hom ≫ M.A ◁ μ[A] ≫ M.a := by
    rw [← assoc]
    exact M.assoc.symm
  calc
    _ = dagger (M.a ▷ A ≫ M.a) ≫ (x ▷ A) ▷ A ≫ M.a ▷ A ≫ M.a := by
      simp only [compress,comp_whiskerRight,DaggerCategory.dagger_comp,dagger_whiskerRight,assoc]
    _ = _ := by
      rw [a]
      simp only [DaggerCategory.dagger_comp,dagger_whiskerLeft,assoc,
        show dagger (α_ M.A A A).hom = _ from associator_unitary _ _ _]
      rw [associator_naturality_left_assoc,Iso.inv_hom_id_assoc,
        ← whisker_exchange_assoc,← assoc (M.A ◁ dagger μ[A]),← whiskerLeft_comp,co,whiskerLeft_id,id_comp]
      rfl

variable [Preadditive C] [Linear ℂ C] [DaggerLinear C] [IsProperDagger C]


theorem compress_faithful (M : RightModules A) {Y : C} (g : M.A ⟶ Y)
    (h : M.compress (g ≫ dagger g) = 0) : g = 0 := by
  have z : dagger M.a ≫ g ▷ A = 0 := by
    apply IsProperDagger.eq_zero_of_comp_dagger_self
    rw [DaggerCategory.dagger_comp,dagger_whiskerRight,DaggerCategory.dagger_dagger,assoc]
    rwa [compress,comp_whiskerRight,assoc] at h
  have u : dagger M.a ≫ M.A ◁ dagger η[A] ≫ (ρ_ M.A).hom = 𝟙 _ := by
    have t : ((ρ_ M.A).inv ≫ M.A ◁ η[A]) ≫ M.a = 𝟙 _ := M.unit
    simpa only [DaggerCategory.dagger_comp,dagger_whiskerLeft,DaggerCategory.dagger_id,
      show dagger (ρ_ M.A).inv = (ρ_ M.A).hom from
        (rightUnitor_unitary M.A).symm] using congrArg dagger t
  rw [← id_comp g,← u,assoc,assoc,← rightUnitor_naturality,
    whisker_exchange_assoc,← assoc,z,Limits.zero_comp]

omit [IsProperDagger C] in
/-- The defect of an intertwiner has square equal to the increase
of its adjoint square under compression. -/
theorem defect_square {M N : RightModules A} (f : M ⟶ N) (m : IsCoisometry M.a)
    (n : IsCoisometry N.a) :
    let d := (dagger M.a ≫ f.f ▷ A) - (f.f ≫ dagger N.a : M.A ⟶ N.A ⊗ A)
    d ≫ dagger d = M.compress (f.f ≫ dagger f.f) - f.f ≫ dagger f.f := by
  let x := dagger M.a ≫ f.f ▷ A
  let y : M.A ⟶ N.A ⊗ A := f.f ≫ dagger N.a
  have ex : x ≫ N.a = f.f := by
    unfold x
    rw [assoc,hom_comm A f,← assoc,m,id_comp]
  have a : x ≫ dagger x = M.compress (f.f ≫ dagger f.f) := by
    simp only [x,compress,DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,dagger_whiskerRight,
      comp_whiskerRight,assoc]
  have b : x ≫ dagger y = f.f ≫ dagger f.f := by
    unfold y
    rw [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,← assoc,ex]
  have c : y ≫ dagger x = f.f ≫ dagger f.f := by
    simpa only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger] using congrArg dagger b
  have d : y ≫ dagger y = f.f ≫ dagger f.f := by
    simp only [y,DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,assoc]
    rw [← assoc (dagger N.a),n,id_comp]
  change (x-y) ≫ dagger (x-y) = _
  rw [dagger_sub,Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.comp_sub,a,b,c,d,
    sub_self,sub_zero]

variable [MonoidalPreadditive C]

theorem intertwine_dagger {M N : RightModules A} (co : IsCoisometry μ[A]) (f : M ⟶ N)
    (m : IsCoisometry M.a) (n : IsCoisometry N.a) :
    dagger M.a ≫ f.f ▷ A = (f.f ≫ dagger N.a : M.A ⟶ N.A ⊗ A) := by
  apply sub_eq_zero.mp
  apply M.compress_faithful
  rw [defect_square f m n]
  have sub (x y : M.A ⟶ M.A) : M.compress (x-y) = M.compress x - M.compress y := by
    have w : (x-y) ▷ A = x ▷ A - y ▷ A := (tensorRight A).map_sub
    rw [compress,w,Preadditive.sub_comp,Preadditive.comp_sub]
    rfl
  rw [sub,compress_compress co,sub_self]

omit [Preadditive C] [Linear ℂ C] [DaggerLinear C] [IsProperDagger C] [MonoidalPreadditive C] in
theorem free_coisometry (co : IsCoisometry μ[A]) (X : C) :
    IsCoisometry ((rightModuleMonad A).free.obj X).a := by
  rw [free_action]
  apply (associator_unitary X A A).coisometry.comp
  simpa only [id_tensorHom] using (IsCoisometry.id X).tensor co

/-- The adjoint of a coisometric action intertwines the action with the free one. -/
theorem action_adjoint (co : IsCoisometry μ[A]) (M : RightModules A) (m : IsCoisometry M.a) :
    M.a ≫ dagger M.a = M.A ◁ dagger μ[A] ≫ (α_ M.A A A).inv ≫ M.a ▷ A := by
  let f : (rightModuleMonad A).free.obj M.A ⟶ M := ⟨M.a,M.assoc.symm⟩
  have t := (intertwine_dagger co f (free_coisometry co M.A) m).symm
  change M.a ≫ dagger M.a = dagger ((α_ M.A A A).hom ≫ M.A ◁ μ[A]) ≫ M.a ▷ A at t
  rwa [DaggerCategory.dagger_comp,dagger_whiskerLeft,assoc,
    show dagger (α_ M.A A A).hom = _ from associator_unitary _ _ _] at t

end RightModules

variable [Preadditive C] [Linear ℂ C] [DaggerLinear C] [IsProperDagger C] [MonoidalPreadditive C]

/-- In a proper dagger category, associativity and unitality promote a
coisometric multiplication to a normalized Q-system. -/
theorem IsCoisometry.normalizedQSystem (co : IsCoisometry μ[A]) : IsNormalizedQSystem A :=
  ⟨UnitaryMultiplication.both (RightModules.action_adjoint co (RightModules.regular A) co), co⟩

theorem normalizedQSystem_iff : IsNormalizedQSystem A ↔ IsCoisometry μ[A] :=
  ⟨fun h => h.special, IsCoisometry.normalizedQSystem⟩

theorem IsNormalizedQSystem.daggerModule_iff_coisometry (h : IsNormalizedQSystem A)
    (M : RightModules A) : h.daggerModule M ↔ IsCoisometry M.a := by
  refine ⟨h.action_coisometry, fun m => ?_⟩
  let s : M ⟶ (rightModuleMonad A).free.obj M.A := by
    refine ⟨dagger M.a,?_⟩
    have t := congrArg dagger (RightModules.action_adjoint h.special M m)
    simp only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,dagger_whiskerRight,
      dagger_whiskerLeft,show dagger (α_ M.A A A).inv = (α_ M.A A A).hom from
        (associator_unitary _ _ _).symm,assoc] at t
    exact t.symm
  apply (h.daggerModule_iff_free_daggerRetract M).mpr
  exact ⟨M.A,⟨s,⟨M.a,M.assoc.symm⟩,Monad.Algebra.Hom.ext m⟩,
    DaggerCategory.dagger_dagger M.a⟩

end CatLib
