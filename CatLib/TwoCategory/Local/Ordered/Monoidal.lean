/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:44:30 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Basic

/-! # Tensor, braiding and duals of ordered local modules

The unit is the regular algebra and the product of two local modules
is the relative tensor against positive induction. The braiding maps
to the ambient crossing under the universal projection. Free local
modules form a strict braided pseudofunctor. Duality follows from the
carrier test `x * y = S.obj`. Compare Décoppet–Xu, Proposition 2.2.1
and Theorem 2.2.3 (https://arxiv.org/abs/2307.02843).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}
attribute [local instance] orderedThin
namespace Local
variable {b : Braiding (gray P)}

instance : One (S.Local b) := ⟨ofFixed S b S.obj (idem S.alg)⟩

instance : Mul (S.Local b) :=
  ⟨fun x y => ofFixed S b (x.obj * y.obj) (by rw [mul_assoc, y.fixedRight])⟩

@[simp] theorem one_obj : (1 : S.Local b).obj = S.obj := rfl
@[simp] theorem mul_obj (x y : S.Local b) : (x * y).obj = x.obj * y.obj := rfl

instance : CommMonoid (S.Local b) where
  one_mul x := ext x.fixedLeft
  mul_one x := ext x.fixedRight
  mul_assoc x y z := ext (mul_assoc x.obj y.obj z.obj)
  mul_comm x y := ext (commute_of_braiding b x.obj y.obj)

instance : MulLeftMono (S.Local b) where
  elim x _ _ h := mul_le_mul' (α := P) (le_refl x.obj) h

instance : MulRightMono (S.Local b) where
  elim x _ _ h := mul_le_mul' (α := P) h (le_refl x.obj)

instance : MonoidalCategory (S.Local b) := monoidalOfOrder _
instance : SymmetricCategory (S.Local b) := symmetricOfOrder _

/-- The tensor represents balanced maps out of the two factors, using
the positive induction of the second factor. -/
def tensorUniversal (x y : S.Local b) (z : LocallyDiscrete P) :
    (LocallyDiscrete.mk (x * y).obj ⟶ z) ≌
      Discrete (Relative.Balanced x.module y.positive.toLeft z) :=
  Relative.universal x.module y.positive.toLeft z

/-- The two-step induction and tensor procedure is composition of interfaces. -/
theorem tensorInterface (x y : S.Local b) : (x * y).positive = y.positive.comp x.positive :=
  Interface.ext rfl

/-- The full Gray braiding on the category of local modules. -/
def braiding (S : Alg P) (b : Braiding (gray P)) : Braiding (gray (S.Local b)) :=
  braidingOfComm mul_comm

/-- The inherited braiding has a coherent symmetry in the ordered case. -/
def symmetry (S : Alg P) (b : Braiding (gray P)) : Symmetry (braiding S b) :=
  symmetryOfComm mul_comm

/-- The forgetful pseudofunctor retains the carrier, including all inequalities. -/
def underlying (S : Alg P) (b : Braiding (gray P)) :
    LocallyDiscrete (S.Local b) ⥤ᵖ LocallyDiscrete P :=
  liftMap ⟨obj, fun _ _ h => h⟩

/-- In this case the forgetful functor intertwines the binary tensor
pseudofunctors strictly. It sends the unit to the given algebra. -/
theorem underlying_tensor (S : Alg P) (b : Braiding (gray P)) :
    (gray (S.Local b)).tensor.comp (underlying S b) =
      Thin.imageTensor (underlying S b) (gray P) :=
  pseudofunctor_ext_of_thin fun _ => rfl

theorem underlying_unit (S : Alg P) (b : Braiding (gray P)) :
    (underlying S b).obj (gray (S.Local b)).unit = LocallyDiscrete.mk S.obj := rfl

/-- The map induced on the relative tensor is exactly the given ambient crossing. -/
theorem underlying_cross (x y : S.Local b) :
    (underlying S b).map ((braiding S b).braid.atPair ⟨x⟩ ⟨y⟩) =
      b.braid.atPair ⟨x.obj⟩ ⟨y.obj⟩ :=
  Subsingleton.elim _ _

/-- The free module on `x` has its unique holonomy. -/
def free (S : Alg P) (b : Braiding (gray P)) (x : P) : S.Local b :=
  (fixedPoints S b).symm (freeRight S x)

@[simp] theorem free_obj (S : Alg P) (b : Braiding (gray P)) (x : P) :
    (free S b x).obj = x * S.obj := rfl

/-- The ordered free and forgetful functors form an adjunction. -/
theorem free_gc (S : Alg P) (b : Braiding (gray P)) : GaloisConnection (free S b) obj :=
  fun x m => S.right_gc x ((fixedPoints S b) m)

def freeAdjunction (S : Alg P) (b : Braiding (gray P)) :
    (free_gc S b).monotone_l.functor ⊣ (free_gc S b).monotone_u.functor :=
  (free_gc S b).adjunction

/-- The free local module construction as a pseudofunctor. -/
def induction (S : Alg P) (b : Braiding (gray P)) :
    LocallyDiscrete P ⥤ᵖ LocallyDiscrete (S.Local b) :=
  liftMap ⟨free S b, (free_gc S b).monotone_l⟩

@[simp] theorem free_mul (S : Alg P) (b : Braiding (gray P)) (x y : P) :
    free S b (x * y) = free S b x * free S b y := by
  apply ext
  change (x * y) * S.obj = x * S.obj * (free S b y).obj
  rw [mul_assoc, mul_assoc x S.obj, fixedLeft, free_obj]

@[simp] theorem free_one (S : Alg P) (b : Braiding (gray P)) : free S b 1 = 1 :=
  ext (one_mul S.obj)

/-- Free induction preserves unit, product, and crossing. The slide
and hexagon comparisons are given by `Thin.StrictBraided`. -/
theorem induction_braided (S : Alg P) (b : Braiding (gray P)) :
    Thin.StrictBraided (induction S b) b (braiding S b) where
  unit := LocallyDiscrete.ext (free_one S b)
  tensor := pseudofunctor_ext_of_thin fun x => LocallyDiscrete.ext (free_mul S b x.1.as x.2.as)
  crossing _ _ := Subsingleton.elim _ _

/-- Free induction recovers every local module after forgetting. -/
theorem underlying_induction (S : Alg P) (b : Braiding (gray P)) :
    (underlying S b).comp (induction S b) = Pseudofunctor.id _ :=
  pseudofunctor_ext_of_thin fun x => LocallyDiscrete.ext (ext x.as.fixedRight)

/-- Exact criterion for duality of two local modules. -/
theorem dual_iff (x y : S.Local b) :
    Nonempty ((gray (S.Local b)).DualPair ⟨x⟩ ⟨y⟩) ↔ x.obj * y.obj = S.obj := by
  rw [dualPair_iff, mul_comm y x]
  exact ⟨fun h => congrArg obj (le_antisymm h.1 h.2), fun h => ⟨(ext h).le, (ext h).ge⟩⟩

/-- Ambient object duals induce duals of local modules by free induction. -/
theorem hasDuals (S : Alg P) (b : Braiding (gray P)) (h : (gray P).HasDuals) :
    (gray (S.Local b)).HasDuals := by
  have aux (x : S.Local b) : ∃ y : S.Local b, x.obj * y.obj = S.obj := by
    obtain ⟨y,hy⟩ := h.right ⟨x.obj⟩
    obtain ⟨p,q⟩ := (dualPair_iff P x.obj y.as).mp hy
    rw [commute_of_braiding b y.as] at q
    refine ⟨free S b y.as, ?_⟩
    rw [free_obj, ← mul_assoc, le_antisymm p q, one_mul]
  exact {
    right := fun x => by
      obtain ⟨y,e⟩ := aux x.as
      exact ⟨⟨y⟩, (dual_iff _ _).mpr e⟩
    left := fun x => by
      obtain ⟨y,e⟩ := aux x.as
      exact ⟨⟨y⟩, (dual_iff _ _).mpr ((commute_of_braiding b _ _).trans e)⟩ }

/-- There is a single local phase precisely when multiplication by
the algebra absorbs every ambient object. -/
theorem trivial_iff (S : Alg P) (b : Braiding (gray P)) :
    Subsingleton (S.Local b) ↔ ∀ x : P, x * S.obj = S.obj := by
  constructor
  · intro h x
    exact congrArg obj (h.elim (free S b x) 1)
  · intro h
    exact ⟨fun x y => ext (x.fixedRight.symm.trans
      ((h x.obj).trans ((h y.obj).symm.trans y.fixedRight)))⟩

end Local
end CatLib.TwoCategory.Gray.Ordered.Alg
