/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:55:38 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.GluingBlocks
public import CatLib.FusionCategory.ModularHeight.GluingProduct
public import CatLib.FusionCategory.ModularHeight.LocalMonodromy

/-! # Pivots from a single branching column

A product decomposition and a block presentation of the algebra suffice.
The result does not require positivity, triviality of the twist on the
vacuum branch, or Lagrangianity of the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- The local labels are indexed by the right branch, so the left branch
at `i` in this statement is the one paired with the dual of `e i`. -/
theorem branching {X M D : Witt.Model ℂ} (p : Witt.Product X M D)
    (hx : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    (R : M.C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject ℂ R)
    (A : D.C) [MonObj A] (hA : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure D.C) {I : Type*} [Fintype I]
    (e : I ≃ SimpleClass (LocalModules R)) (H : I → X.C) (nz : ∀ i, ¬ IsZero (H i))
    (dec : A ≅ ⨁ fun i => p.F.obj (H i) ⊗ p.G.obj (e i).rep.obj.A) :
    letI := LocalModules.braidedFusion ℂ R hR
    letI := (LocalModules.braidedFusion ℂ R hR).rigid
    letI := RightModules.negativeFusion ℂ A hA
    ∀ w : (Skeleton (LocalModules R))ˣ, w ^ 2 = 1 →
      (∀ i, r.θ.hom.app (p.F.obj (H i) ⊗ p.G.obj (e i).rep.obj.A) =
        (((monodromyHom (LocalModules R) w).simpleScalar ℂ (e i) : ℂ)⁻¹) •
          𝟙 (p.F.obj (H i) ⊗ p.G.obj (e i).rep.obj.A)) →
      ∃ E : PivotalStructure (RightModules A) ≃
        {g : (Skeleton M.C)ˣ // Occurs g ((fromSkeleton (LocalModules R)).obj w.val).obj.A},
        (∀ u, slopeOrder u = orderOf ((E u).val ^ 2)) ∧
        ∀ u (k : ℕ), Occurs (((E u).val ^ 2) ^ k) R := by
  let := LocalModules.braidedFusion ℂ R hR
  let := (LocalModules.braidedFusion ℂ R hR).rigid
  let := RightModules.negativeFusion ℂ A hA
  intro w sq tw
  let W := (fromSkeleton (LocalModules R)).obj w.val
  let B (i : I) := p.F.obj (H i) ⊗ p.G.obj (e i).rep.obj.A
  let a (i : I) := (monodromyHom (LocalModules R) w).simpleScalar ℂ (e i)
  let S (g : (Skeleton M.C)ˣ) := Occurs g W.obj.A
  let T (v : (Skeleton D.C)ˣ) := (monodromyHom D.C v).app A ≫ r.θ.hom.app A = 𝟙 A
  have iff (g : (Skeleton M.C)ˣ) : S g ↔ T (p.rightUnits g) := by
    unfold S T
    rw [occurs_iff_columns R hR M.nd w g,
      cancels_iff_blocks r _ B a dec tw, ← e.forall_congr_right]
    exact forall_congr' fun i => (p.rightUnits_scalar_iff g _ _ (nz i) _).symm
  let E : (Skeleton M.C)ˣ ≃ (Skeleton D.C)ˣ := Equiv.ofBijective p.rightUnits
    ⟨p.rightUnits_injective, p.rightUnits_surjective hx⟩
  let b : Subtype S ≃ Subtype T := E.subtypeEquiv iff
  obtain ⟨f,hf⟩ := pivotEquiv A hA r D.nd
  refine ⟨f.trans b.symm,?_,fun u k =>
    occurs_square_pow R hR w sq _ (b.symm (f u)).property k⟩
  intro u
  let g := (b.symm (f u)).val
  have eq : p.rightUnits g = (f u).val := congrArg Subtype.val (b.apply_symm_apply (f u))
  change slopeOrder u = orderOf (g ^ 2)
  rw [hf, ← eq, ← map_pow, orderOf_injective p.rightUnits p.rightUnits_injective]

end CatLib.ModularHeight
