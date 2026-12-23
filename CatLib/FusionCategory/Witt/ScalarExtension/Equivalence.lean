/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:41:20 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ScalarExtension.Algebraic
public import CatLib.FusionCategory.Witt.ScalarExtension.Tower

/-! # Invariance of the Witt group under extension of algebraically closed fields -/

@[expose] public section
noncomputable section
namespace CatLib.Witt.ChangeField
open CategoryTheory MonoidalCategory DeligneTensorProduct ScalarExtension
open scoped Classical ScalarExtension TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type} (L : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [IsAlgClosed L] [CharZero L] [Algebra K L]

local notation "A" => algebraicClosure ℚ L

/-- The algebraic elements of the target already come from the source. -/
theorem factor : ∃ f : (A) →+* K, ∀ a, algebraMap K L (f a) = a.val := by
  have e (a : A) : ∃ x : K, algebraMap K L x = a.val := by
    apply IntermediateField.mem_bot.mp
    rw [← (IsAlgClosed.algebraicClosure_eq_bot_iff K L).mpr (inferInstance : IsAlgClosed K)]
    exact mem_algebraicClosure_iff.mpr
      (IsAlgebraic.tower_top K (mem_algebraicClosure_iff.mp a.property))
  choose f hf using e
  have inj := (algebraMap K L).injective
  exact ⟨{ toFun := f
           map_one' := inj (by rw [hf,map_one]; rfl)
           map_zero' := inj (by rw [hf,map_zero]; rfl)
           map_add' := fun a b => inj (by rw [hf,map_add,hf,hf]; rfl)
           map_mul' := fun a b => inj (by rw [hf,map_mul,hf,hf]; rfl) },hf⟩

attribute [local instance] extended ScalarExtension.linear

theorem exists_form (Y : Model L) :
    ∃ X : Model K, Nonempty (LinearBraidedEquivalence L (model L X).C Y.C) := by
  obtain ⟨X,⟨E⟩⟩ := form Y
  obtain ⟨f,h⟩ := factor (K:=K) L
  let := f.toAlgebra
  let : IsScalarTower (A) K L := IsScalarTower.of_algebraMap_eq fun a => (h a).symm
  let := extended L (model K X)
  exact ⟨model K X,⟨(tower K L X).symm.trans E⟩⟩

theorem surjective : Function.Surjective (embedding (K:=K) L) := by
  intro y
  obtain ⟨Y,_,rfl⟩ := exists_anisotropic y
  obtain ⟨X,⟨E⟩⟩ := exists_form (K:=K) L Y
  refine ⟨classOf X,?_⟩
  rw [embedding_class]
  exact of_equivalence (X:=model L X) (Y:=Y) E

/-- Scalar extension preserves and reflects Witt equivalence and realizes
every class over the larger field. -/
def equivalence : WittGroup K ≃+ WittGroup L :=
  AddEquiv.ofBijective (embedding L) ⟨injective L,surjective L⟩

@[simp] theorem equivalence_class (X : Model K) :
    equivalence L (classOf X) = classOf (model L X) :=
  embedding_class L X

end CatLib.Witt.ChangeField
