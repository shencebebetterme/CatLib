/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:58:41 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.FreePairing

/-! # The action on the modular object

On a free module the counit of the free-forgetful adjunction acts by
multiplication. Its restriction to invariant vectors acts by the character
of left multiplication on the integral object.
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

attribute [local instance] projectiveFree
variable (χ : A ⟶ Mon.trivial C)

/-- Equation (5.2) with the integral inclusion on both sides. -/
def Integral.Character {C : Type*} [Category* C] [MonoidalCategory C] {A : Mon C}
    {e : A ⟶ Mon.trivial C} {I : C} (d : Integral e I) (χ : A ⟶ Mon.trivial C) : Prop :=
  A.X ◁ d.ι ≫ μ[A.X] = χ.hom ▷ I ≫ (λ_ I).hom ≫ d.ι

def multiply (A : Mon C) (P : C) : (free A).obj (P ⊗ A.X) ⟶ (free A).obj P :=
  ⟨((free A).obj P).a,((free A).obj P).assoc.symm⟩

def scalar (P : C) : P ⊗ A.X ⟶ P := P ◁ χ.hom ≫ (ρ_ P).hom

theorem Integral.into_multiply (h : d.Character χ) (P : C) (x : 𝟙_ C ⟶ (P ⊗ A.X) ⊗ I) :
    d.into (P ⊗ A.X) x ≫ multiply A P = d.into P (x ≫ scalar χ P ▷ I) := by
  apply Monad.Algebra.Hom.ext
  change (x ≫ (P ⊗ A.X) ◁ d.ι) ≫ (α_ P A.X A.X).hom ≫ P ◁ μ[A.X] =
    (x ≫ scalar χ P ▷ I) ≫ P ◁ d.ι
  rw [assoc,assoc,associator_naturality_right_assoc,← whiskerLeft_comp,h,scalar]
  monoidal

theorem extend_multiply {P : C} (g : P ⟶ M.A) :
    extend (M := M) (g ▷ A.X ≫ M.a) = multiply A P ≫ extend (M := M) g := by
  apply Monad.Algebra.Hom.ext
  change _ = ((free A).obj P).a ≫ (extend (M := M) g).f
  rw [← hom_comm,extend_f,extend_f]

theorem Integral.onFree_action (h : d.Character χ) (P : C) [Projective P] (g : P ⟶ M.A) :
    letI := projective_tensor_right P A.X
    d.onFree p (P ⊗ A.X) (g ▷ A.X ≫ M.a) = d.onFree p (P ⊗ A.X) (scalar χ P ≫ g) := by
  let := projective_tensor_right P A.X
  ext x
  rw [d.onFree_natural p (scalar χ P) g]
  change p.form _ (extend (M := M) (g ▷ A.X ≫ M.a)) (d.into (P ⊗ A.X) x) =
    p.form _ (extend (M := M) g) (d.into P _)
  rw [extend_multiply,p.natural,d.into_multiply χ h]

include p in
theorem Integral.action (h : d.Character χ) : M.a = scalar χ M.A := by
  let g := Projective.π M.A
  let : Epi (g ▷ A.X) := (tensorRight A.X).map_epi g
  apply (cancel_epi (g ▷ A.X)).mp
  let := projective_tensor_right (Projective.over M.A) A.X
  rw [(d.onFree p _).injective (d.onFree_action p χ h _ g)]
  unfold scalar
  rw [← whisker_exchange_assoc]
  erw [rightUnitor_naturality,assoc]

include p in
theorem Integral.formula (h : d.Character χ) :
    Nonempty (M ≅ (restrictCharacter A χ).obj (modular k C ⊗ (Iᘁ : C))) := by
  obtain ⟨j,_⟩ := d.underlying p
  refine ⟨Monad.Algebra.isoMk j ?_⟩
  rw [d.action p χ h,restrictCharacter_action]
  change j.hom ▷ A.X ≫ _ = _
  rw [← whisker_exchange_assoc]
  erw [rightUnitor_naturality]
  unfold scalar
  rw [assoc]

end CatLib.Augmented
