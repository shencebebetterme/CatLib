/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:57:25 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.IntegralObject

/-! # Computing the Nakayama object of the trivial module

The formula for the underlying object needs only an augmentation. Test
the defining pairing on free modules on projectives, then use rigidity
and the universal property of the integral.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory MonoidalCategory Category Limits RightModules Radford
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {A : Mon C} {e : A ⟶ Mon.trivial C} {I : C} (d : Integral e I)
    {M : RightModules A.X} (p : ProjectiveNakayama.Pair k (trivial e) M)

theorem exists_pair (k : Type*) [Field k] {C : Type*} [Category* C]
    [FiniteMultitensorCategory k C] {A : Mon C} (e : A ⟶ Mon.trivial C) :
    ∃ M : RightModules A.X, Nonempty (ProjectiveNakayama.Pair k (trivial e) M) := by
  let := finiteAbelian_of_preservesFiniteColimits k A.X
  exact ProjectiveNakayama.exists_pair k (trivial e)

local instance projectiveFree (P : C) [Projective P] : Projective ((free A).obj P) :=
  (freeAdjunction A.X).map_projective P inferInstance

def extend {P : C} (f : P ⟶ M.A) : (free A).obj P ⟶ M :=
  ((freeAdjunction A.X).homEquiv P M).symm f

theorem extend_f {P : C} (f : P ⟶ M.A) : (extend (M := M) f).f = f ▷ A.X ≫ M.a := by
  unfold extend
  rw [Adjunction.homEquiv_counit]
  change f ▷ A.X ≫ (rightModuleMonad A.X).map (𝟙 M.A) ≫ M.a = _
  erw [(rightModuleMonad A.X).map_id,id_comp]

def Integral.onFree (P : C) [Projective P] :
    (P ⟶ M.A) ≃ Module.Dual k (𝟙_ C ⟶ P ⊗ I) :=
  ((freeAdjunction A.X).homEquiv P M).symm.trans
    ((p.form ((free A).obj P)).toEquiv.trans (d.invariants k P).dualMap.toEquiv)

def base (k : Type*) [Field k] {C : Type*} [Category* C]
    [FiniteMultitensorCategory k C] (I P : C) [Projective P] :
    (P ⟶ modular k C ⊗ (Iᘁ : C)) ≃ Module.Dual k (𝟙_ C ⟶ P ⊗ I) :=
  (tensorRightHomEquiv P I (Iᘁ) (modular k C)).symm.trans
    ((modularPair k C).formOnRight P I).toEquiv

theorem base_natural {P Q : C} [Projective P] [Projective Q] (f : P ⟶ Q)
    (g : Q ⟶ modular k C ⊗ (Iᘁ : C)) (x : 𝟙_ C ⟶ P ⊗ I) :
    base k I P (f ≫ g) x = base k I Q g (x ≫ f ▷ I) := by
  let := projective_tensor_right P I
  let := projective_tensor_right Q I
  change (modularPair k C).form _ ((tensorRightHomEquiv _ I (Iᘁ) _).symm (f ≫ g)) x =
    (modularPair k C).form _ ((tensorRightHomEquiv _ I (Iᘁ) _).symm g) _
  rw [tensorRightHomEquiv_symm_naturality,(modularPair k C).natural]

theorem Integral.onFree_natural {P Q : C} [Projective P] [Projective Q] (f : P ⟶ Q)
    (g : Q ⟶ M.A) (x : 𝟙_ C ⟶ P ⊗ I) :
    d.onFree p P (f ≫ g) x = d.onFree p Q g (x ≫ f ▷ I) := by
  change p.form _ (extend (M := M) (f ≫ g)) (d.into P x) =
    p.form _ (extend (M := M) g) (d.into Q (x ≫ f ▷ I))
  have h : extend (M := M) (f ≫ g) = (free A).map f ≫ extend (M := M) g := by
    apply Monad.Algebra.Hom.ext
    change _ = f ▷ A.X ≫ (extend (M := M) g).f
    rw [extend_f,extend_f,comp_whiskerRight,assoc]
  rw [h,p.natural]
  congr 1
  apply Monad.Algebra.Hom.ext
  change (x ≫ P ◁ d.ι) ≫ f ▷ A.X = (x ≫ f ▷ I) ≫ Q ◁ d.ι
  rw [assoc,assoc,whisker_exchange]

include d p in
theorem Integral.underlying :
    ∃ j : M.A ≅ modular k C ⊗ (Iᘁ : C), ∀ (P : C) [Projective P] (g : P ⟶ M.A),
      base k I P (g ≫ j.hom) = d.onFree p P g := by
  obtain ⟨j,h⟩ := exists_iso_of_projective_yoneda
    (fun P _ => (d.onFree p P).trans (base k I P).symm) (by
      intro P Q _ _ f g
      apply (base k I P).injective
      ext x
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply,base_natural,Integral.onFree_natural])
  exact ⟨j,fun P _ g => by rw [← h]; exact (base k I P).apply_symm_apply _⟩

end CatLib.Augmented
