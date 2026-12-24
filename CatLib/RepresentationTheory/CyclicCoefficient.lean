/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:59:29 +08:00
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Algebra.Bilinear

/-! # Realization of a coefficient by its translates

For a linear functional c on an algebra A, the image of y ↦ (x ↦ c(xy))
is the smallest possible representation space realizing c. The class of
one is cyclic and evaluation at one separates its translates.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicCoefficient
open Module LinearMap
set_option backward.isDefEq.respectTransparency false
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] (c : A →ₗ[k] k)

def column : A →ₗ[k] A →ₗ[k] k where
  toFun y := c.comp (mulRight k y)
  map_add' x y := by ext; simp [mul_add]
  map_smul' a x := by ext; simp

abbrev space := LinearMap.range (column c)
def vector (y : A) : space c := (column c).rangeRestrict y

theorem column_apply (y x : A) : column c y x = c (x*y) := rfl
theorem vector_apply (y x : A) : (vector c y).val x = c (x*y) := rfl

def op (a : A) : End k (space c) where
  toFun f := ⟨f.val.comp (mulRight k a),by
    obtain ⟨b,hb⟩ := f.property
    refine ⟨a*b,?_⟩
    ext x
    rw [← hb]
    exact congrArg c (mul_assoc x a b).symm⟩
  map_add' f g := by ext; rfl
  map_smul' r f := by ext; rfl

def action : A →ₐ[k] End k (space c) where
  toFun := op c
  map_add' x y := by
    ext f a
    change f.val (a*(x+y)) = f.val (a*x) + f.val (a*y)
    rw [mul_add,map_add]
  map_zero' := by
    ext f a
    change f.val (a*0) = 0
    rw [mul_zero,map_zero]
  map_one' := by
    ext f a
    change f.val (a*1) = f.val a
    rw [mul_one]
  map_mul' x y := by
    ext f a
    exact congrArg f.val (mul_assoc a x y).symm
  commutes' r := by
    ext f a
    change f.val (a*algebraMap k A r) = r • f.val a
    rw [← Algebra.commutes,← Algebra.smul_def,map_smul]

theorem act (a : A) (f : space c) (x : A) : (action c a f).val x = f.val (x*a) := rfl

theorem action_vector (x y : A) : action c x (vector c y) = vector c (x*y) := by
  ext a
  rw [act,vector_apply,vector_apply,mul_assoc]

theorem cyclic (f : space c) : ∃ a, action c a (vector c 1) = f := by
  obtain ⟨a,ha⟩ := f.property
  exact ⟨a,by rw [action_vector,mul_one]; exact Subtype.ext ha⟩

def coordinate : space c →ₗ[k] k := (LinearMap.applyₗ 1).comp (space c).subtype

theorem realize (a : A) : coordinate c (action c a (vector c 1)) = c a := by
  change (action c a (vector c 1)).val 1 = _
  rw [act,vector_apply,one_mul,mul_one]

theorem separates (f : space c) (h : ∀ a, coordinate c (action c a f) = 0) : f = 0 := by
  ext x
  have q : f.val (1*x) = 0 := h x
  simpa using q


/-- The dimension of any realization of c bounds the rank of its translates. -/
theorem minimal {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : A →ₐ[k] End k V) (v : V) (f : V →ₗ[k] k)
    (eq : ∀ a, f (ρ a v) = c a) : finrank k (space c) ≤ finrank k V := by
  let e : V →ₗ[k] A →ₗ[k] k :=
    { toFun x := f.comp ((LinearMap.applyₗ x).comp ρ.toLinearMap)
      map_add' x y := by ext; simp
      map_smul' r x := by ext; simp }
  have le : space c ≤ LinearMap.range e := by
    rintro _ ⟨a,rfl⟩
    refine ⟨ρ a v,?_⟩
    ext x
    change f (ρ x (ρ a v)) = c (x*a)
    rw [← eq,map_mul,End.mul_apply]
  exact (Submodule.finrank_mono le).trans (LinearMap.finrank_range_le e)


/-- The rank may be computed on any spanning family, with repetitions
allowed on both sides of the coefficient matrix. -/
theorem dimension {ι : Type*} (w : ι → A) (span : Submodule.span k (Set.range w) = ⊤) :
    finrank k (space c) =
      finrank k (Submodule.span k (Set.range fun j i => c (w i * w j))) := by
  let test : space c →ₗ[k] ι → k :=
    { toFun f i := f.val (w i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have inj : Function.Injective test := by
    intro f g h
    apply Subtype.ext
    refine LinearMap.ext_on span ?_
    rintro _ ⟨i,rfl⟩
    exact congrFun h i
  rw [← LinearMap.finrank_range_of_inj inj]
  apply congrArg (fun s : Submodule k (ι → k) => finrank k s)
  rw [← Submodule.map_top,← (column c).range_rangeRestrict,← LinearMap.range_comp,
    ← Submodule.map_top,← span,Submodule.map_span]
  apply congrArg (Submodule.span k)
  ext v
  constructor
  · rintro ⟨x,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩

end CatLib.CyclicCoefficient
