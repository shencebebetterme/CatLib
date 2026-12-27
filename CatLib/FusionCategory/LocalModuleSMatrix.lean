/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:13:30 +08:00
-/
module

public import CatLib.FusionCategory.EtaleTrace
public import CatLib.FusionCategory.LocalModuleBranching
public import CatLib.FusionCategory.LocalModuleTwistTrace
public import CatLib.FusionCategory.EssentialImage
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import CatLib.Modular.OrderTwoRows

/-! # Branching of S-matrices under condensation

Decomposing the twist trace of a free module tensored with a local one
reduces the comparison to Frobenius reciprocity and the vanishing of
the twist trace on nonlocal simple modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (r : RibbonStructure C)

section
variable [Fintype (SimpleClass C)]

/-- The ambient twist need not be in the image of the functor. Only
additivity of the functor is needed to decompose its trace. -/
theorem twistTrace_image {D : Type*} [Category* D] [FusionCategory k D]
    [Fintype (SimpleClass D)] (F : D ⥤ C) [F.Additive] (X : D) :
    ribbonTrace k r (F.obj X) (r.θ.hom.app (F.obj X)) =
      ∑ i : SimpleClass D, (Module.finrank k (i.rep ⟶ X) : k) *
        ribbonTrace k r (F.obj i.rep) (r.θ.hom.app (F.obj i.rep)) := by
  rw [ribbonTrace_sum_simples]
  simp_rw [hom_finrank_image k F _ X, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← ribbonTrace_sum_simples]

private theorem twistTrace_iso {X Y : C} (e : X ≅ Y) :
    ribbonTrace k r X (r.θ.hom.app X) = ribbonTrace k r Y (r.θ.hom.app Y) := by
  rw [ribbonTrace_sum_simples, ribbonTrace_sum_simples]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun z : ℕ => (z : k) * _) (Linear.homCongr k (Iso.refl i.rep) e).finrank_eq

end

variable (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
    (ht : r.θ.hom.app A = 𝟙 A)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass (LocalModules A)
local notation "R" => SimpleClass (RightModules A)
local notation "b" => ribbon k A h r ht
local notation "a" => pivotalDimension k r.toBraidingTwist.toPivotal A

/-- Only the local constituents of a right module contribute to its ambient
twist trace. Forgetting a local module multiplies the trace by the dimension of A. -/
theorem twistTrace_local_sum [Fintype I] [Fintype J] (X : RightModules A) :
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    ribbonTrace k r X.A (r.θ.hom.app X.A) =
      (a) * ∑ j : J, (Module.finrank k (j.rep.obj ⟶ X) : k) *
        ribbonTrace k (b) j.rep ((b).θ.hom.app j.rep) := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let := SimpleClass.fintype k (RightModules A)
  let := BraidedFusionCategory.ofExisting k C
  have hn : ribbonTrace k r A (𝟙 A) ≠ 0 := by
    rw [ribbonTrace_id_eq_pivotalDimension]
    exact h.pivotalDimension_ne_zero r ht
  let U := (rightModuleMonad A).forget
  let L := (IsLocalModule A).ι
  let ff := (IsLocalModule A).fullyFaithfulι
  let (j : J) : Simple j.rep.obj := FusionImage.simple k L ff j.rep
  let inc : J → R := fun j => SimpleClass.of j.rep.obj
  have inj : Function.Injective inc := by
    intro i j e
    obtain ⟨v⟩ := SimpleClass.of_eq_iff.mp e
    exact (SimpleClass.of_rep i).symm.trans ((SimpleClass.of_eq_iff.mpr
      ⟨ff.preimageIso v⟩).trans (SimpleClass.of_rep j))
  refine (twistTrace_image k r U X).trans ?_
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective inc inj _ _ (fun m hm => ?_) (fun j => ?_)).symm
  · refine mul_eq_zero_of_right _
      (RightModules.ribbonTrace_twist_eq_zero_of_not_local k A h r ht hn m.rep (fun loc => hm ?_))
    let M : LocalModules A := ⟨m.rep, loc⟩
    let e := LinearEquiv.ofBijective (L.mapLinearMap k (X := M) (Y := M)) (ff.map_bijective M M)
    let : Simple M := (IsMultifusionCategory.semisimple (k := k) M).simple_of_end_finrank_one k
      (e.finrank_eq.trans (finrank_endomorphism_simple_eq_one k m.rep))
    exact ⟨SimpleClass.of M, ((SimpleClass.of_eq_iff (X := (SimpleClass.of M).rep.obj) (Y := m.rep)).mpr
      ⟨L.mapIso (SimpleClass.repOfIso M)⟩).trans (SimpleClass.of_rep m)⟩
  · let e : (inc j).rep ≅ j.rep.obj := SimpleClass.repOfIso j.rep.obj
    rw [(Linear.homCongr k e (Iso.refl X)).finrank_eq, twistTrace_iso k r (U.mapIso e),
      mul_left_comm, ← ribbonTrace_id_eq_pivotalDimension]
    exact congrArg (_ * ·) (ribbonTrace_forget k A h r ht hn j.rep ((b).θ.hom.app j.rep)).symm

/-- Multiplicity of a local simple in a free module tensored with a local
module. Moving the local factor across the Hom space before applying
adjunction avoids any comparison of the two chosen duals. -/
theorem free_tensor_local_multiplicity [Fintype J] (i : I) (M : LocalModules A) (p : J) :
    letI := h.1.1
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    Module.finrank k (p.rep.obj ⟶ (rightModuleMonad A).free.obj i.rep ⊗ M.obj) =
      ∑ j : J, Module.finrank k (p.rep ⟶ j.rep ⊗ M) * restrictionCoeff k (forget A) i j := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let L := (IsLocalModule A).ι
  let : Simple p.rep.obj := FusionImage.simple k L (IsLocalModule A).fullyFaithfulι p.rep
  let N := (Mᘁ : LocalModules A)
  let : ExactPairing M.obj N.obj := mapExactPairing L M N
  let T := rightModuleMonad A
  refine (simple_hom_finrank_swap k p.rep.obj _).trans
    ((tensorRightHomLinearEquiv k (T.free.obj i.rep) M.obj N.obj p.rep.obj).finrank_eq.trans
      ((adjointHomLinearEquiv k T.adj i.rep (p.rep ⊗ N).obj).finrank_eq.symm.trans ?_))
  refine (hom_finrank_image k (forget A) i.rep (p.rep ⊗ N)).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· * restrictionCoeff k (forget A) i j)
    ((tensorRightHomLinearEquiv k j.rep M N p.rep).finrank_eq.symm.trans
      (simple_hom_finrank_swap k p.rep (j.rep ⊗ M)).symm)

/-- The ambient twist trace on the tensor product of a generator with a
local module can be computed entirely inside the category of local modules. -/
theorem twistTrace_tensor_local [Fintype I] [Fintype J] (i : I) (M : LocalModules A) :
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    ribbonTrace k r (i.rep ⊗ M.obj.A) (r.θ.hom.app (i.rep ⊗ M.obj.A)) =
      (a) * ∑ j : J, (restrictionCoeff k (forget A) i j : k) *
        ribbonTrace k (b) (j.rep ⊗ M) ((b).θ.hom.app (j.rep ⊗ M)) := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let T := rightModuleMonad A
  let e := T.forget.mapIso (RightModules.freeTensorIso A i.rep M.obj)
  refine (twistTrace_iso k r e).trans
    ((twistTrace_local_sum k r A h ht (T.free.obj i.rep ⊗ M.obj)).trans ?_)
  congr 1
  dsimp only [T]
  simp_rw [free_tensor_local_multiplicity k A h i M, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [ribbonTrace_sum_simples, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Kirillov–Ostrik, Theorem 4.1, in unnormalized form. This argument
requires neither nondegeneracy of the ambient braiding nor positivity. -/
theorem sMatrix_restriction_over [Fintype I] [Fintype J] :
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    let B := branchMatrixOver k A
    r.sMatrix k * B = (a) • (B * (b).sMatrix k) := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  change r.sMatrix k * Matrix.of (fun i j => (restrictionCoeff k (forget A) i j : k)) =
    (a) • (Matrix.of (fun i j => (restrictionCoeff k (forget A) i j : k)) * (b).sMatrix k)
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hi : twistScalar k r i ≠ 0 :=
    endScalar_ne_zero_of_isIso (split_of_isAlgClosed C k i.rep) (r.θ.hom.app i.rep)
  have hj : twistScalar k (b) j ≠ 0 :=
    endScalar_ne_zero_of_isIso (split_of_isAlgClosed (LocalModules A) k j.rep) ((b).θ.hom.app j.rep)
  apply mul_left_cancel₀ (mul_ne_zero hi hj)
  refine Eq.trans ?_ (((twistTrace_image k r (tensorLeft i.rep) j.rep.obj.A).symm.trans
    (twistTrace_tensor_local k r A h ht i j.rep)).trans ?_)
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    change _ * (_ * (restrictionCoeff k (forget A) p j : k)) =
      (restrictionCoeff k (forget A) p j : k) *
        ribbonTrace k r (i.rep ⊗ p.rep) (r.θ.hom.app (i.rep ⊗ p.rep))
    rw [← twist_mul_sMatrix_over]
    have e := twist_restriction k A h r ht p j
    dsimp only at e
    linear_combination -twistScalar k r i * r.sMatrix k i p * e
  · rw [mul_left_comm _ (a)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← twist_mul_sMatrix_over, Matrix.of_apply]
    have e := twist_restriction k A h r ht i p
    dsimp only at e
    linear_combination -twistScalar k (b) j * (b).sMatrix k p j * e

end CatLib.LocalModules
