/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:46:23 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Product
public import CatLib.FusionCategory.Center.CanonicalLagrangian
public import CatLib.FusionCategory.Center.LagrangianRank
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.TensorCategory.Condensation.ReverseLocal

/-! # Recognizing Drinfeld centers by Lagrangian algebras

A Lagrangian algebra `L` yields a linear braided equivalence `C ≃ Z(C_L)`.
Conversely, transport the canonical algebra of `Z(B)` across any braided equivalence.
See Davydov, Müger, Nikshych and Ostrik, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter CentralCondensation
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Model k)

/-- An actual single-center witness `C ≃ Z(B)` over the same field. -/
def IsCenter : Prop :=
  ∃ (B : Type (u+1)) (_ : Category.{u} B) (_ : FusionCategory k B),
    Nonempty (LinearBraidedEquivalence k X.C (Center B))

/-- The existence of a connected étale algebra `L` of dimension `√FPdim(C)`. -/
def HasLagrangian : Prop := ∃ L : Mon X.C, IsLagrangianAlgebra k L.X

/-- Central induction for the negative relative tensor convention realizes the
original braiding on `C`. The witness fusion category is the category of right modules. -/
theorem isCenter_of_lagrangian (L : X.C) [MonObj L] (lag : IsLagrangianAlgebra k L) :
    IsCenter X := by
  let original : BraidedCategory X.C := inferInstance
  let := lag.1.1.1
  let comm := RightModules.commutative_reverse L
  let nr := nondegenerate_reverse X.nd
  let := reverseBraiding X.C
  let := comm
  have rev : IsLagrangianAlgebra k L := ⟨⟨⟨comm,lag.1.1.2⟩,lag.1.2⟩,lag.2⟩
  let := RightModules.rigid k L rev.1.1.2
  let := RightModules.fusion k L rev.1
  let J := induction L
  let : J.IsEquivalence := lagrangian_induction k L rev nr
  let b := inductionBraided L
  let a : J.Additive := inductionAdditive k L
  let s : J.Linear k := inductionLinear k L
  exact ⟨RightModules L, inferInstance, inferInstance,
    ⟨@LinearBraidedEquivalence.mk k _ X.C (Center (RightModules L))
      _ _ _ _ original _ _ _ _ _ J.asEquivalence b a s⟩⟩

/-- A category braided equivalent to a center contains the transported canonical algebra. -/
theorem IsCenter.hasLagrangian {X : Model k} (h : IsCenter X) : HasLagrangian X := by
  obtain ⟨B,c,f,⟨E⟩⟩ := h
  let := FusionCategory.center k B
  exact ⟨E.symm.equiv.functor.mapMon.obj (canonicalAlgebra k B),
    (canonicalAlgebra_lagrangian k B).map E.symm.equiv⟩

/-- A nondegenerate braided fusion category is a Drinfeld center exactly when it
contains a Lagrangian algebra. -/
theorem isCenter_iff_hasLagrangian : IsCenter X ↔ HasLagrangian X := by
  refine ⟨IsCenter.hasLagrangian, ?_⟩
  rintro ⟨L,lag⟩
  exact isCenter_of_lagrangian X L.X lag

/-- A braided equivalence `C ≃ Z(B)` yields `[C] = 0`. -/
theorem IsCenter.class_eq_zero {X : Model k} (h : IsCenter X) : classOf X = 0 := by
  obtain ⟨B,c,f,⟨E⟩⟩ := h
  exact (of_equivalence (X := X) (Y := center k B) E).trans (center_zero k B)

/-- A Lagrangian algebra on `C ⊠ Dʳᵉᵛ` identifies the two Witt classes. -/
theorem class_eq_of_lagrangian_product (Y : Model k)
    (h : HasLagrangian (X.tensor Y.reverse)) : classOf X = classOf Y := by
  have z := ((isCenter_iff_hasLagrangian _).mpr h).class_eq_zero
  rwa [tensor_class, reverse_class, ← sub_eq_add_neg, sub_eq_zero] at z

end CatLib.Witt
