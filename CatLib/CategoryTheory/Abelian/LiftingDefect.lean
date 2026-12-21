/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:34:48 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition
public import CatLib.CategoryTheory.Abelian.HomLengthBound
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Measuring failure of projective lifting

Test maps into one fixed object against an epimorphism from a projective.
The dimension of the cokernel of the induced map is additive. It detects
projectivity on summands of the test object.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveLifting
open CategoryTheory Category Limits Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] {D : Type*} [Category* D] [Abelian D] [Linear k D]
    [FiniteAbelianCategory k D] (Y : D)

def size (X : D) : ℕ := finrank k (X ⟶ Y)

def defect (X : D) : ℕ := size k Y X - finrank k (Linear.rightComp k X (Projective.π Y)).range

theorem le_size (X : D) : defect k Y X ≤ size k Y X := Nat.sub_le _ _

theorem zero_iff (X : D) : defect k Y X = 0 ↔
    Function.Surjective (Linear.rightComp k X (Projective.π Y)) := by
  let q := Linear.rightComp k X (Projective.π Y)
  rw [defect,size,Nat.sub_eq_zero_iff_le,← LinearMap.range_eq_top]
  exact ⟨fun h => Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le q.range) h),
    fun h => by rw [h,finrank_top]⟩

theorem projective (X : D) [Projective X] : defect k Y X = 0 :=
  (zero_iff k Y X).mpr (fun f => Projective.factors f (Projective.π Y))

theorem positive {X : D} (i : Retract X Y) (h : ¬ Projective X) : 0 < defect k Y X := by
  refine Nat.pos_of_ne_zero (fun hz => ?_)
  obtain ⟨g,hg⟩ := (zero_iff k Y X).mp hz i.i
  change g ≫ Projective.π Y = i.i at hg
  exact h (Retract.projective (Y := Projective.over Y)
    ⟨g,Projective.π Y ≫ i.r,by rw [← assoc,hg,i.retract]⟩)

omit [FiniteAbelianCategory k D] in
theorem size_iso {X Z : D} (e : X ≅ Z) : size k Y X = size k Y Z :=
  (Linear.homCongr k e (Iso.refl Y)).finrank_eq

theorem size_epi {X Z : D} (p : X ⟶ Z) [Epi p] : size k Y Z ≤ size k Y X :=
  LinearMap.finrank_le_finrank_of_injective (f := Linear.leftComp k Y p)
    (fun _ _ h => (cancel_epi p).mp h)

theorem size_sum (X Z : D) : size k Y (X ⊞ Z) = size k Y X + size k Y Z := by
  let e : (X ⊞ Z ⟶ Y) ≃ₗ[k] (X ⟶ Y) × (Z ⟶ Y) := {
    toFun f := (biprod.inl ≫ f,biprod.inr ≫ f)
    invFun p := biprod.desc p.1 p.2
    left_inv f := by ext <;> simp
    right_inv p := by simp
    map_add' f g := by simp [Preadditive.comp_add]
    map_smul' r f := by simp }
  exact e.finrank_eq.trans Module.finrank_prod

theorem size_biproduct {ι : Type*} [Fintype ι] (V : ι → D) [HasBiproduct V] :
    size k Y (⨁ V) = ∑ i, size k Y (V i) :=
  (biproductHomLinearEquiv k V Y).finrank_eq.trans (Module.finrank_pi_fintype _)

theorem balance (X : D) :
    defect k Y X + size k (Projective.over Y) X =
      size k Y X + size k (kernel (Projective.π Y)) X := by
  let q := Linear.rightComp k X (Projective.π Y)
  let i := Linear.rightComp k X (kernel.ι (Projective.π Y))
  have hi : Function.Injective i := fun _ _ h => (cancel_mono (kernel.ι _)).mp h
  have h : q.ker = i.range := by
    ext f
    refine ⟨fun a => ⟨kernel.lift _ f a,kernel.lift_ι _ _ _⟩,?_⟩
    rintro ⟨g,rfl⟩
    simp [q,i,LinearMap.mem_ker]
  have eq := q.finrank_range_add_finrank_ker
  rw [h,LinearMap.finrank_range_of_inj hi] at eq
  have le := Submodule.finrank_le q.range
  change finrank k (X ⟶ Y) - finrank k q.range + finrank k (X ⟶ Projective.over Y) =
    finrank k (X ⟶ Y) + finrank k (X ⟶ kernel (Projective.π Y))
  omega

theorem defect_iso {X Z : D} (e : X ≅ Z) : defect k Y X = defect k Y Z := by
  apply Nat.add_right_cancel (m := size k (Projective.over Y) Z)
  rw [balance,← size_iso k _ e,← size_iso k _ e,← size_iso k _ e,balance]

theorem defect_sum (X Z : D) : defect k Y (X ⊞ Z) = defect k Y X + defect k Y Z := by
  have e := balance k Y (X ⊞ Z)
  simp only [size_sum] at e
  have := balance k Y X
  have := balance k Y Z
  omega

theorem defect_biproduct {ι : Type*} [Fintype ι] (V : ι → D) [HasBiproduct V] :
    defect k Y (⨁ V) = ∑ i, defect k Y (V i) := by
  apply Nat.add_right_cancel (m := size k (Projective.over Y) (⨁ V))
  rw [balance,size_biproduct,size_biproduct,size_biproduct,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (balance k Y (V i)).symm

end CatLib.ProjectiveLifting
