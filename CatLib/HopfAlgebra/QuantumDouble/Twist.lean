/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:47:56 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MapTwist
public import CatLib.HopfAlgebra.QuasiExponent.Twist
public import CatLib.HopfAlgebra.Quantum.TwistedQuasitriangular

/-! # Twisting the Drinfeld double via the braided equivalence of centers -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble.Twist
open CategoryTheory MonoidalCategory FiniteModuleRep Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid centerRigid repFiniteTensor centerFiniteTensor
local notation "B" => reconstructed k H
local notation "C" => Center (FiniteModuleRep k H)

theorem pair_ext {a b : B ⊗[k] B}
    (h : ∀ (X Y : C) (t : X.1.V ⊗[k] Y.1.V), pairAction k H X Y a t = pairAction k H X Y b t) :
    a = b := by
  let := (QuantumDouble.isFiberFunctor k H).finite
  refine FiberEnd.tensor₂_ext k (fiber k H) fun X Y x y => ?_
  change TensorProduct.map (((comparison k H).obj X).eval x) (((comparison k H).obj Y).eval y) _ =
    TensorProduct.map (((comparison k H).obj X).eval x) (((comparison k H).obj Y).eval y) _
  rw [← tensorAction_apply_tmul,← tensorAction_apply_tmul]
  exact h X Y _

theorem pair_comul (X Y : C) (a : B) (t : X.1.V ⊗[k] Y.1.V) :
    pairAction k H X Y (Coalgebra.comul (R := k) a) t = (a.asHom.app (X ⊗ Y)).hom t := by
  let := (QuantumDouble.isFiberFunctor k H).finite
  induction t with
  | tmul x y =>
    rw [tensorAction_apply_tmul]
    exact FiberEnd.comul_apply k (fiber k H) a x y
  | add a b ha hb => simp only [map_add, ha, hb]

theorem pair_lift (X Y : C) (t : H ⊗[k] H) :
    pairAction k H X Y (Algebra.TensorProduct.map (ofAlgebra k H) (ofAlgebra k H) t) =
      ModuleRep.tensorAction X.1.asModuleRep Y.1.asModuleRep t := by
  induction t with
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

variable {k H} {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)
local notation "L" => IsBialgebraTwist.push (ofBialgebra k H) J
local notation "D" => reconstructed k (TwistedBy J)
local notation "E" => QuasiExponent.doubleEquiv hJ

theorem push_action (X Y : C) :
    pairAction k H X Y (L).val =
      ModuleRep.tensorAction X.1.asModuleRep Y.1.asModuleRep J.val :=
  pair_lift k H X Y J.val

theorem comul :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    ∀ a : D, Algebra.TensorProduct.map (E).toAlgHom (E).toAlgHom (Coalgebra.comul (R := k) a) =
      ((L)⁻¹).val * Coalgebra.comul (R := k) ((E) a) * (L).val := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  let := retagMonoidal J hJ
  let F := FusionCenter.mapEquivalence (retagEquivalence J).functor
  intro a
  apply (L).isUnit.mul_right_inj.mp
  rw [← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]
  apply pair_ext
  intro X Y t
  have pair (v : D ⊗[k] D) :
      pairAction k H X Y (Algebra.TensorProduct.map (E).toAlgHom (E).toAlgHom v) =
        pairAction k (TwistedBy J) (F.obj X) (F.obj Y) v := by
    induction v with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,pair_comul,pair]
  erw [pair_comul k (TwistedBy J) (F.obj X) (F.obj Y) a]
  have nat := a.asHom.naturality (Functor.LaxMonoidal.μ F X Y)
  have eq := congrArg (fun f => ModuleCat.Hom.hom f t) nat
  erw [push_action]
  exact eq.symm

theorem counit :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    ∀ a : D, Coalgebra.counit (R := k) ((E) a) = Coalgebra.counit (R := k) a := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  let := retagMonoidal J hJ
  let F := FusionCenter.mapEquivalence (retagEquivalence J).functor
  intro a
  have nat := a.asHom.naturality (Functor.LaxMonoidal.ε F)
  exact congrArg (fun f => ModuleCat.Hom.hom f (1:k)) nat

def hopfEquiv :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    letI := TwistedBy.hopfAlgebra (hJ.map (ofBialgebra k H))
    (D) ≃ₐc[k] TwistedBy (L) := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  let := TwistedBy.hopfAlgebra (hJ.map (ofBialgebra k H))
  exact BialgEquiv.ofAlgEquiv (E : (D) ≃ₐ[k] TwistedBy (L))
    (AlgHom.ext (counit hJ)) (AlgHom.ext (comul hJ))

open Functor.LaxMonoidal
theorem crossing {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [MonoidalCategory C₁]
    [MonoidalCategory C₂] [BraidedCategory C₁] [BraidedCategory C₂] (F : C₁ ⥤ C₂)
    [F.Braided] (X Y : C₁) :
    (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X = μ F X Y ≫ F.map (β_ Y X).inv := by
  rw [← cancel_epi (β_ (F.obj Y) (F.obj X)).hom,Iso.hom_inv_id_assoc,
    ← Functor.LaxBraided.braided_assoc,← F.map_comp,Iso.hom_inv_id,F.map_id,Category.comp_id]

open TensorLeg

variable (k H) in
theorem swap_action (X Y : C) (v : B ⊗[k] B) (t : X.1.V ⊗[k] Y.1.V) :
    TensorProduct.comm k X.1.V Y.1.V
      (pairAction k H X Y (Algebra.TensorProduct.comm k (B) (B) v) t) =
    pairAction k H Y X v (TensorProduct.comm k X.1.V Y.1.V t) := by
  induction v with
  | tmul a b =>
    induction t with
    | tmul x y => rfl
    | add a b ha hb => simp only [map_add,ha,hb]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]

variable (k H) in
theorem cross_action (X Y : C) (t : X.1.V ⊗[k] Y.1.V) :
    TensorProduct.comm k X.1.V Y.1.V (pairAction k H X Y (universalR k H).val t) =
      (β_ Y X).inv.f.hom.hom t := by
  have e : (Center.forget _).mapIso (β_ Y X) = Y.2.β X.1 := Iso.ext rfl
  rw [universalR_apply]
  exact congrArg (fun f => f.hom.hom t) (congrArg Iso.inv e).symm

theorem map_R :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    Algebra.TensorProduct.map (E).toAlgHom (E).toAlgHom (universalR k (TwistedBy J)).val =
      (twistR (L) (universalR k H)).val := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  let := retagMonoidal J hJ
  let F := FusionCenter.mapEquivalence (retagEquivalence J).functor
  apply (flipUnit (L)).isUnit.mul_right_inj.mp
  rw [twistR,Units.val_mul,Units.val_mul,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]
  apply pair_ext
  intro X Y t
  have pair (v : D ⊗[k] D) :
      pairAction k H X Y (Algebra.TensorProduct.map (E).toAlgHom (E).toAlgHom v) =
        pairAction k (TwistedBy J) (F.obj X) (F.obj Y) v := by
    induction v with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  apply (TensorProduct.comm k X.1.V Y.1.V).injective
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,cross_action]
  change TensorProduct.comm k X.1.V Y.1.V (pairAction k H X Y
    (Algebra.TensorProduct.comm k (B) (B) (L).val) _) = _
  rw [swap_action,push_action,push_action,pair]
  erw [cross_action k (TwistedBy J) (F.obj X) (F.obj Y)]
  exact congrArg (fun f => f.f.hom.hom t) (crossing F X Y)

/-- Etingof–Gelaki Proposition 3.2. The Hopf isomorphism transports
the canonical R-matrix to the actual twisted quasitriangular structure. -/
theorem quasitriangular_equiv :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    letI := TwistedBy.hopfAlgebra (hJ.map (ofBialgebra k H))
    ∃ e : (D) ≃ₐc[k] TwistedBy (L),
      Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom
        (quasitriangular k (TwistedBy J)).R.val =
      ((quasitriangular k H).twist (hJ.map (ofBialgebra k H))).R.val := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  let := TwistedBy.hopfAlgebra (hJ.map (ofBialgebra k H))
  exact ⟨hopfEquiv hJ,map_R hJ⟩

end CatLib.QuantumDouble.Twist
