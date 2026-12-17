/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:36:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SuperReductionMonoidal
public import CatLib.TensorCategory.Tannaka.Homogeneous

/-! # Parity and the Koszul symmetry after specialization

The signs on homogeneous bases define a tensor involution. The braiding
on the extended category then gives precisely the signed crossing on
the reduced spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace SuperFrame.Reduction
open OddLine Tannaka Functor.LaxMonoidal ModuleCat.MonoidalCategory
open scoped TensorProduct
variable {k : Type*} [Field k] {K : Type w} [Field K] [Algebra k K]
    {A C : Type*} [Category* A] [Category* C]
    [MonoidalCategory C] [Preadditive C] [SymmetricCategory C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] {F : A ⥤ C}
    (D : SuperFrame.Reduction k F K) {X Y Z : A} {a b c : Bool}
variable [CharZero k]

/-- Diagonal action of parity on the frame. -/
def parity (X : A) : D.functor.obj X ⟶ D.functor.obj X :=
  ModuleCat.ofHom (show ((D.P X).ι → K) →ₗ[K] ((D.P X).ι → K) from
    { toFun := fun v j => if (D.P X).degree j then -v j else v j
      map_add' := by
        intros
        funext j
        cases h : (D.P X).degree j <;> simp [h,add_comm]
      map_smul' := by
        intros
        funext j
        cases h : (D.P X).degree j <;> simp [h] })

theorem parity_vector (x : line D.L a ⟶ F.obj X) :
    D.parity X (D.vector x) = if a then -D.vector x else D.vector x := by
  change (fun j => if (D.P X).degree j then -((D.P X).coords D.u D.t x j)
      else (D.P X).coords D.u D.t x j) =
    if a then -((D.P X).coords D.u D.t x) else (D.P X).coords D.u D.t x
  funext j
  by_cases e : a = (D.P X).degree j
  · subst a
    split <;> rfl
  · simp [coords, D.u.eval_zero_of_ne D.t e, ite_apply]

theorem parity_square (X : A) : D.parity X ≫ D.parity X = 𝟙 _ := by
  apply D.ext_vector
  intro a x
  cases a <;> simp [D.parity_vector]

theorem parity_natural (f : X ⟶ Y) :
    D.functor.map f ≫ D.parity Y = D.parity X ≫ D.functor.map f := by
  apply D.ext_vector
  intro a x
  cases a <;> simp [D.parity_vector,D.map_vector]

variable [MonoidalCategory A]
section
variable [F.Monoidal]

theorem parity_tensor (X Y : A) :
    μ D.functor X Y ≫ D.parity (X ⊗ Y) =
    (D.parity X ⊗ₘ D.parity Y) ≫ μ D.functor X Y := by
  apply D.ext_tensor
  intro a b x y
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, D.tensor_vector, D.parity_vector,
    tensorHom_tmul, D.parity_vector,D.parity_vector]
  cases a <;> cases b <;> simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg,D.tensor_vector]

theorem parity_unit : ε D.functor ≫ D.parity (𝟙_ A) = ε D.functor := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change D.parity (𝟙_ A) (ε D.functor 1) = ε D.functor 1
  rw [D.unit_one, D.parity_vector]
  rfl

/-- The tensor automorphism specifying the grading. -/
def involution : TensorAut D.functor :=
  Aut.of (LaxMonoidalFunctor.isoOfComponents
    (fun X => ⟨D.parity X,D.parity X,D.parity_square X,D.parity_square X⟩)
    D.parity_natural D.parity_unit D.parity_tensor)

theorem involution_square : D.involution * D.involution = 1 := by
  apply Aut.ext
  apply Iso.ext
  apply LaxMonoidalFunctor.hom_ext
  apply NatTrans.ext
  exact funext D.parity_square

end

omit [MonoidalCategory A] in
theorem sign_vector [NeZero (2 : K)] (x : line D.L a ⟶ F.obj X) (y : line D.L b ⟶ F.obj Y) :
    Parity.sign K (D.parity X) (D.parity Y) (D.vector x ⊗ₜ[K] D.vector y) =
      if a && b then -(D.vector x ⊗ₜ[K] D.vector y) else (D.vector x ⊗ₜ[K] D.vector y) := by
  have part {X : A} {a : Bool} (x : line D.L a ⟶ F.obj X) :
      slice (D.parity X) a (D.vector x) = D.vector x := by
    cases a
    · change (2 : K)⁻¹ • (D.vector x + D.parity X (D.vector x)) = _
      rw [D.parity_vector, ite_eq_right (by decide), ← two_smul K, inv_smul_smul₀ (NeZero.ne _)]
    · change (2 : K)⁻¹ • (D.vector x - D.parity X (D.vector x)) = _
      rw [D.parity_vector, ite_eq_left rfl, sub_neg_eq_add, ← two_smul K, inv_smul_smul₀ (NeZero.ne _)]
  have e := slice_sign (D.parity_square X) (D.parity_square Y) a b
  have act : (slice (D.parity X) a ⊗ₘ slice (D.parity Y) b)
      (D.vector x ⊗ₜ[K] D.vector y) = D.vector x ⊗ₜ[K] D.vector y := by
    rw [tensorHom_tmul, part, part]
  have q := congrArg (fun f : D.functor.obj X ⊗ D.functor.obj Y ⟶ D.functor.obj X ⊗ D.functor.obj Y =>
    f (D.vector x ⊗ₜ[K] D.vector y)) e
  split <;> rename_i h <;> simp only [h,ite_true,Bool.false_eq_true,ite_false,ModuleCat.comp_apply,act] at q
  · exact q.trans (congrArg Neg.neg act)
  · exact q

theorem braided [BraidedCategory A] [F.Braided] [NeZero (2 : K)] (X Y : A) :
    μ D.functor X Y ≫ D.functor.map (β_ X Y).hom =
      (Parity.sign K (D.parity X) (D.parity Y) ≫
        (β_ (D.functor.obj X) (D.functor.obj Y)).hom) ≫ μ D.functor Y X := by
  apply D.ext_tensor
  intro a b x y
  simp only [ModuleCat.comp_apply, D.tensor_vector, D.map_vector, D.sign_vector]
  rw [Category.assoc,Category.assoc,Functor.LaxBraided.braided,
    BraidedCategory.braiding_naturality_assoc,← Category.assoc,D.u.mulIso_braiding]
  have swap : (β_ (D.functor.obj X) (D.functor.obj Y)).hom
      (D.vector x ⊗ₜ[K] D.vector y) = D.vector y ⊗ₜ[K] D.vector x := rfl
  split <;> simp only [Preadditive.neg_comp,D.vector_neg, map_neg,swap,
    D.tensor_vector, Category.assoc]
  · exact congrArg Neg.neg (D.vector_cast (Bool.xor_comm a b) _)
  · exact D.vector_cast (Bool.xor_comm a b) _

end SuperFrame.Reduction
end CatLib
