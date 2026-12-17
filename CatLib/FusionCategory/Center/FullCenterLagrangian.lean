/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:59:50 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterComparison
public import CatLib.FusionCategory.Center.FullCenter
public import CatLib.FusionCategory.Center.CanonicalLagrangian
public import CatLib.FusionCategory.Center.DominantMorita
public import CatLib.FusionCategory.LagrangianTransport

/-! # Lagrangian full centers

For a nonzero indecomposable semisimple category of modules, the central
action is an equivalence by double duality. It carries the full center to
the canonical algebra of the dual, hence the full center is Lagrangian.
See Davydov–Müger–Nikshych–Ostrik, *The Witt group of non-degenerate braided
fusion categories*, Proposition 4.8.
-/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits DualModuleCategory FusionCenter
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] {A : C} [MonObj A] (P : FullCenter A)
local notation "ModA" => RightModules A
local notation "D" => DualModuleCategory C ModA k
local instance (X : C) : PreservesFiniteColimits (actionLeft ModA X) := (actionLeft_exact X).2
local notation "J" => centerAction C ModA k

/-- For nonzero indecomposable semisimple C_A, Z(A) is connected étale
with FPdim(Z(A))² = FPdim(Z(C)). -/
theorem lagrangian [Nonempty (SimpleClass (RightModules A))]
    (ss : ∀ m : RightModules A, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A)) :
    letI := FusionCategory.center k C
    IsLagrangianAlgebra k P.obj := by
  let := FusionCategory.center k C
  let := RightModules.finiteAbelian k (Mon.mk A)
  let := fusion (C := C) k ss irr
  let := (fusion (C := C) k ss irr).rigid
  let := FusionCategory.center k D
  let (m : ModA) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let s : SimpleClass ModA := Classical.choice inferInstance
  let : (doubleDualAction k C ModA).IsEquivalence :=
    doubleDualIsEquivalence k ss s.rep (Simple.not_isZero _)
  let : (J).IsEquivalence := centerActionIsEquivalenceOfDoubleDual k C ModA
  let : (J).asEquivalence.functor.Monoidal := (inferInstance : (J).Monoidal)
  let : (J).asEquivalence.functor.Linear k := (inferInstance : (J).Linear k)
  apply IsLagrangianAlgebra.of_map (J).asEquivalence
  let a := FusionCategory.centralInductionAdjunction k D
  let e : (J).obj P.obj ≅ (canonicalAlgebra k D).X := asIso (canonicalComparison k P a)
  let : IsMonHom e.hom := canonicalComparison_isMonHom k P a
  let : IsMonHom e.symm.hom := (inferInstance : IsMonHom e.inv)
  exact (canonicalAlgebra_lagrangian k D).of_iso e.symm

end CatLib.FullCenter
