/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:08:25 +08:00
-/
module

public import CatLib.FusionCategory.Braid.BlockSquare
public import CatLib.FusionCategory.Braid.StableBlocks

/-! # Finite braid images by three successive fiber squares -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid.Blocks
open CategoryTheory MonoidalCategory DeligneTensorProduct
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open ArtinBraid FourSquaresPairing
attribute [local instance] fusionProductCategory ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 550000
universe u
variable {k G A : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [Group G] [Fintype G] [CommGroup A] [Finite A]

/-- Uniform sufficiency of a given pairing and permutation action.
The category and grading may change with each squaring. -/
def Sufficient (b : A →* A →* kˣ) (s : G → (A ≃* A)) : Prop :=
  ∀ {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {γ : FusionGrading k C G} (B : Blocks γ A),
    IsIntegralFusion (C := C) k → γ.neutralClasses.fpDim ^ 2 ≤ Nat.card A →
    B.b = b → B.perm = s → PropertyF (Center C)

def twin (s : G → (A ≃* A)) (g : G) := (s g).prodCongr (s g)

omit [CharZero k] [Fintype G] [Finite A] in
theorem descend {b : A →* A →* kˣ} {s : G → (A ≃* A)}
    (h : Sufficient (double b) (twin s)) : Sufficient b s := by
  intro C c t f γ B int size hb hs
  let := SimpleClass.fintype k (FusionProduct k C C)
  let := SimpleClass.fintype k (fiberSquare γ)
  apply fiber_descent γ
  apply h B.square (square_integral γ int)
  · rw [square_neutral_dim,Nat.card_prod,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (sq_nonneg _) size _
  · exact congrArg double hb
  · exact congrArg twin hs

theorem sufficient (b : A →* A →* kˣ) (s : G → (A ≃* A)) : Sufficient b s := by
  apply descend
  apply descend
  apply descend
  intro C c d f γ B int size hb hs
  let := Fintype.ofFinite (Four A)
  obtain ⟨t,nat,iso⟩ := natural_graph (A := A) kˣ
  let a : Four A ↪ Four A × Four A := ⟨fun x => (x,t x),fun _ _ h => congrArg Prod.fst h⟩
  apply IsGroupTheoreticalFusion.center_propertyF (k := k)
  apply B.groupTheoretical int a
  · intro g
    refine ⟨(twin (twin s) g).toEquiv,fun x => ?_⟩
    rw [hs]
    exact Prod.ext rfl (nat (s g).toMonoidHom x)
  · intro i j
    rw [hb]
    exact iso b i j
  · rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.cast_mul] at size
    nlinarith [show (0 : ℝ) ≤ Fintype.card (Four A) from Nat.cast_nonneg _]

/-- For an integral graded fusion category a sufficiently large system
of neutral monodromy blocks implies property F for the entire center.
The blocks need not themselves admit an invariant Lagrangian. -/
theorem center_propertyF {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G} (B : Blocks γ A)
    (int : IsIntegralFusion (C := C) k) (size : γ.neutralClasses.fpDim ^ 2 ≤ Nat.card A) :
    PropertyF (Center C) :=
  sufficient B.b B.perm B int size rfl rfl

end CatLib.DiagonalBraid.Blocks
