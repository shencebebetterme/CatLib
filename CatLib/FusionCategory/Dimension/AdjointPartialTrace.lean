/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:15:02 +08:00
-/
module

public import CatLib.TensorCategory.Module.TensorAdjointProjection
public import CatLib.TensorCategory.Pivotal.PairedTrace
public import CatLib.TensorCategory.Pivotal.Restriction
public import CatLib.TensorCategory.Pivotal.SphericalTrace
public import CatLib.FusionCategory.ModularHeight.Criterion
public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.FusionCategory.Dimension.SphericalAdjunction

/-! # Traces under the right adjoint of a pivotal tensor functor

A right adjoint is a module functor. It therefore commutes with partial trace
over the acting object. Applying this to an idempotent on a free object gives
the dimension of the image of any retract under the right adjoint.

For a dominant central functor, pivotal descent and restriction to the center
supply the compatible pivots needed for the dimension index.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
open FusionCenter Frobenius.PivotalTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section Action
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] (G : M ⥤ N) [G.LaxLeftLinear C]
  (X Y : C) [ExactPairing X Y] [ExactPairing Y X]

/-- Closing a strand acting on an object of a module category. -/
def actionClosure {m : M} (f : X ⊙ₗ m ⟶ X ⊙ₗ m) : m ⟶ m :=
  (actionDualAdjunction M Y X).unit.app m ≫ Y ⊴ₗ f ≫
    (actionDualAdjunction M X Y).counit.app m

/-- A module functor preserves closure of the acting strand. -/
theorem actionClosure_map {m : M} (f : X ⊙ₗ m ⟶ X ⊙ₗ m)
    (g : X ⊙ₗ G.obj m ⟶ X ⊙ₗ G.obj m) (h : g ≫ μₗ G X m = μₗ G X m ≫ G.map f) :
    actionClosure X Y g = G.map (actionClosure X Y f) := by
  dsimp only [actionClosure]
  rw [Functor.map_comp, Functor.map_comp, ← ModuleLineator.unit G, Category.assoc,
    Category.assoc, ← μₗ_naturality_right_assoc, ← actionHomRight_comp_assoc, ← h,
    actionHomRight_comp_assoc, ModuleLineator.counit]

end Action

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] {G : D ⥤ C} (a : F ⊣ G)

section Pairing
variable (X Y : C) [ExactPairing X Y] [ExactPairing Y X]

/-- The action on the tensor unit closes with the transported cup and cap. -/
theorem actionClosure_unit (f : F.obj X ⟶ F.obj X) :
    letI := leftAction F
    actionClosure (m := 𝟙_ D) X Y ((ρ_ (F.obj X)).hom ≫ f ≫ (ρ_ (F.obj X)).inv) =
      (mapExactPairing F Y X).coevaluation' ≫ F.obj Y ◁ f ≫
        (mapExactPairing F X Y).evaluation' := by
  change (((λ_ (𝟙_ D)).inv ≫ Functor.LaxMonoidal.ε F ▷ (𝟙_ D)) ≫
    F.map (η_ Y X) ▷ (𝟙_ D) ≫ Functor.OplaxMonoidal.δ F Y X ▷ (𝟙_ D) ≫
    (α_ _ _ _).hom) ≫ F.obj Y ◁ ((ρ_ (F.obj X)).hom ≫ f ≫ (ρ_ (F.obj X)).inv) ≫
    ((α_ _ _ _).inv ≫ Functor.LaxMonoidal.μ F Y X ▷ (𝟙_ D)) ≫
    F.map (ε_ X Y) ▷ (𝟙_ D) ≫ Functor.OplaxMonoidal.η F ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom =
    (Functor.LaxMonoidal.ε F ≫ F.map (η_ Y X) ≫ Functor.OplaxMonoidal.δ F Y X) ≫
    F.obj Y ◁ f ≫ Functor.LaxMonoidal.μ F Y X ≫ F.map (ε_ X Y) ≫ Functor.OplaxMonoidal.η F
  monoidal

end Pairing

private theorem actionClosure_regular {X Y T : C} [ExactPairing X Y] [ExactPairing Y X]
    (f : X ⊗ T ⟶ X ⊗ T) :
    partialTraceLeft (η_ Y X) (ε_ X Y) f = actionClosure (m := T) X Y f := by
  change partialTraceLeft (η_ Y X) (ε_ X Y) f =
    ((λ_ T).inv ≫ η_ Y X ▷ T ≫ (α_ Y X T).hom) ≫
    Y ◁ f ≫ (α_ Y X T).inv ≫ ε_ X Y ▷ T ≫ (λ_ T).hom
  dsimp only [partialTraceLeft]
  monoidal

variable [RightRigidCategory C] [RightRigidCategory D]
  (p : PivotalStructure C) (q : PivotalStructure D)
  (hp : ∀ X : C, q.iso.app (F.obj X) = (push F (Pairings.ofLift (p.iso.app X))).liftIso)

private theorem rightTrace_tensor {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    p.rightTrace f =
      p.rightTrace (partialTraceLeft (bidualCup (p.iso.app X)) (ε_ X (Xᘁ)) f) := by
  let x : X ≅ (doubleDual C).obj X := p.iso.app X
  let y : Y ≅ (doubleDual C).obj Y := p.iso.app Y
  have e : p.iso.app (X ⊗ Y) = (x ⊗ᵢ y) ≪≫ doubleDualTensor X Y := Iso.ext (p.tensor X Y)
  have t := tensorRightClosure x y f
  rw [← e] at t
  exact (dualQuantumTrace_eq_closure (p.iso.app (X ⊗ Y)) f).symm.trans t

include hp a in
/-- Closing the free strand before applying the right adjoint gives
the same scalar as taking the trace after applying it. -/
theorem adjoint_rightTrace (hs : p.IsTraceSpherical) {X : C} (f : F.obj X ⟶ F.obj X) :
    p.rightTrace (G.map f) = p.rightTrace (G.map (q.rightTrace f)) := by
  let P : Pairings X := Pairings.ofLift (p.iso.app X)
  let := leftAction F
  let := tensoratorLineator F
  let := ModuleLineator.strong (C := C) F
  let := ModuleAdjunction.rightAdjointLinear (C := C) a
  let e : X ⊗ G.obj (𝟙_ D) ≅ G.obj (F.obj X ⊗ 𝟙_ D) := asIso (μₗ G X (𝟙_ D))
  let l := e ≪≫ G.mapIso (ρ_ (F.obj X))
  let g := l.hom ≫ G.map f ≫ l.inv
  have hc : partialTraceLeft (bidualCup (p.iso.app X)) (ε_ X (Xᘁ)) g =
      G.map (q.rightTrace f) := by
    let := P.forward
    let := P.backward
    rw [PivotalStructure.rightTrace_pairings _ (hp X)]
    have close := actionClosure_regular (X := X) (Y := P.dual) g
    refine close.trans ((actionClosure_map G X P.dual (m := 𝟙_ D)
      ((ρ_ (F.obj X)).hom ≫ f ≫ (ρ_ (F.obj X)).inv) g ?_).trans
      (congrArg G.map (actionClosure_unit F X P.dual f)))
    change g ≫ e.hom = e.hom ≫ _
    simp [g, l]
  have cyc := pivotalEndTrace_cyclic p (l.hom ≫ G.map f) l.inv
  rw [Category.assoc, ← Category.assoc l.inv, Iso.inv_hom_id, Category.id_comp] at cyc
  rw [← hc, ← rightTrace_tensor]
  rw [← hs, ← hs]
  exact cyc.symm

end CatLib.TensorFunctor

namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory FusionCenter Frobenius.PivotalTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D]

/-- The right adjoint scales dimensions by the dimension of its value on the unit. -/
theorem dimension_rightAdjoint (F : C ⥤ D) [F.Monoidal] (G : D ⥤ C) [G.Linear k] (a : F ⊣ G)
    (p : PivotalStructure C) (q : PivotalStructure D)
    (hp : p.IsSpherical) (hq : q.IsSpherical)
    (pres : ∀ X : C, q.iso.app (F.obj X) = (push F (Pairings.ofLift (p.iso.app X))).liftIso)
    (dom : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X))) (Y : D) :
    pivotalDimension k p (G.obj Y) = pivotalDimension k q Y * pivotalDimension k p (G.obj (𝟙_ D)) := by
  obtain ⟨X, ⟨i⟩⟩ := dom Y
  have sp := p.isTraceSpherical_of_isSpherical k hp
  have sq := q.isTraceSpherical_of_isSpherical k hq
  have eq := adjoint_rightTrace F a p q pres sp (i.r ≫ i.i)
  rw [← sp, ← sp, ← sq, Functor.map_comp, PivotalStructure.leftTrace,
    pivotalEndTrace_cyclic, ← Functor.map_comp, i.retract, G.map_id,
    PivotalStructure.leftTrace, PivotalStructure.leftTrace, pivotalEndTrace_cyclic q, i.retract] at eq
  have e : pivotalEndTrace q (𝟙 Y) = pivotalDimension k q Y • 𝟙 (𝟙_ D) := by
    rw [pivotalEndTrace, Category.id_comp]
    exact quantumDimension_asHom k _
  rw [e, G.map_smul, G.map_id, pivotalEndTrace, pivotalEndTrace,
    Category.id_comp, Linear.smul_comp, Category.id_comp, quantumDimension_asHom k,
    quantumDimension_asHom k] at eq
  let := FusionCategory.simpleUnit (C := C) k
  have eq' := smul_left_injective k (id_nonzero (𝟙_ C)) eq
  exact eq'.trans ((quantumDimensionLinear k (G.obj (𝟙_ D))).map_smul _ _)

variable (J : C ⥤ Center D) [J.Monoidal] [J.Full] [J.Faithful]
local notation "F" => J ⋙ Center.forget D

open Functor.LaxMonoidal Functor.OplaxMonoidal
omit [J.Full] [J.Faithful] [IsAlgClosed k] in
/-- Dual comparison for a central functor survives forgetting the half-braiding. -/
theorem dualComparison_forget (X : C) :
    dualComparison F X = (Center.forget D).mapIso (dualComparison J X) := by
  symm
  apply rightDualIso_unique
  have h := congrArg Center.Hom.f (rightDualIso_coevaluation
    (RightRigidCategory.rightDual (J.obj X)).exact (mapExactPairing J X (Xᘁ : C)))
  change _ = (𝟙 _ ≫ (ε J).f) ≫ (J.map (η_ X (Xᘁ))).f ≫
    (δ J X (Xᘁ : C)).f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact h

omit [IsAlgClosed k] in
/-- The pivot on the target agrees with restriction from its center. -/
theorem restrict_forget (q : PivotalStructure D) (X : C) :
    q.iso.app ((F).obj X) =
      (push F (Pairings.ofLift (((centerPivotal q).restrict J).iso.app X))).liftIso := by
  apply Iso.ext
  rw [push_ofLift]
  have h := congrArg Center.Hom.f ((centerPivotal q).restrict_component J X)
  simp only [doubleComparison, Iso.trans_hom, Iso.symm_hom, dualIso, Center.comp_f,
    centerRightMate_underlying] at h
  simp only [doubleComparison, dualComparison_forget, Iso.trans_hom, Iso.symm_hom, dualIso,
    Functor.mapIso_hom, Functor.mapIso_inv]
  exact h.symm

/-- Computing dimensions in the center or after forgetting gives the same result. -/
theorem restrict_dimension [CharZero k] [J.Linear k] (q : PivotalStructure D) (X : C) :
    pivotalDimension k q (J.obj X).1 =
      pivotalDimension k ((centerPivotal q).restrict J) X := by
  let := FusionCategory.center k D
  rw [← pivotalDimension_centerPivotal k q (J.obj X)]
  have h := (centerPivotal q).restrict_leftTrace J (𝟙 X)
  rw [J.map_id, PivotalStructure.leftTrace, PivotalStructure.leftTrace, pivotalEndTrace,
    pivotalEndTrace, Category.id_comp, Category.id_comp, quantumDimension_asHom k,
    quantumDimension_asHom k, J.map_smul, J.map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Functor.Monoidal.ε_η] at h
  let := FusionCategory.simpleUnit (C := Center D) k
  exact smul_left_injective k (id_nonzero (𝟙_ (Center D))) h

end CatLib.TensorFunctor

namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory FusionCenter Frobenius.PivotalTransport
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] [BraidedCategory C]
  (J : C ⥤ Center D) [J.Braided] [J.Full] [J.Faithful] [J.Linear k] [J.Additive]
  (G : D ⥤ C) [G.Linear k] (a : (J ⋙ Center.forget D) ⊣ G)
  (dom : ∀ Y : D, ∃ X, Nonempty (Retract Y (J.obj X).1))

open PivotalDescent

include dom a in
/-- A fully faithful braided lift of a dominant tensor functor computes the
index from the spherical dimension of the induced algebra. -/
theorem central_index (r : RibbonStructure C) (ht : r.θ.hom.app (G.obj (𝟙_ D)) = 𝟙 _) :
    TensorCategory.globalDim k D * pivotalDimension k r.toPivotal (G.obj (𝟙_ D)) =
      TensorCategory.globalDim k C := by
  have fixed := (fixesUnit_iff J G a r.toBraidingTwist).mpr ht
  obtain ⟨q,hq⟩ := (exists_induced_iff J r.toBraidingTwist dom).mpr fixed
  have sq : q.IsSpherical := by
    have source : pivotalSlopeAut k r.toPivotal ^ 1 = 1 := by
      apply (pivotalSlopeAut_pow_eq_one_iff _ _).mpr
      intro i
      have e : pivotalDimension k r.toPivotal i.rep = pivotalDimension k r.toPivotal (i.repᘁ : C) :=
        congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (r.isSpherical i.rep)
      rw [pow_one, pivotalSlope, ← e, div_self (show pivotalDimension k r.toPivotal i.rep ≠ 0 from
        simple_quantumDimension_ne_zero k (X := i.rep) (r.toPivotal.iso.app i.rep))]
    have target := (pivotalSlopeAut_pow_eq_one_iff q 1 (k := k)).mpr
      ((slope_pow_iff J r.toBraidingTwist q hq dom 1 (k := k)).mpr source)
    rw [pow_one] at target
    intro X
    apply (TensorCategory.unitEndEquiv (k := k) (C := D)).symm.injective
    change pivotalDimension k q X = pivotalDimension k q (Xᘁ : D)
    rw [← pivotalSlopeAut_trace, target, TensorIdentityAut.one_app, Category.id_comp]
    rfl
  let p := (centerPivotal q).restrict J
  have sp : p.IsSpherical := PivotalStructure.IsSpherical.restrict J (centerPivotal_spherical sq)
  have comp (X : C) : pivotalDimension k r.toPivotal X = pivotalDimension k p X := by
    let := SimpleClass.fintype k C
    rw [pivotalDimension_sum_simples k r.toPivotal, pivotalDimension_sum_simples k p]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
    exact (dimension J r.toBraidingTwist q hq i.rep (k := k)).symm.trans
      (restrict_dimension k J q i.rep)
  rw [comp]
  exact globalDim_of_spherical_adjunction k p q sp sq _ G a
    (fun X _ => restrict_dimension k J q X)
    (dimension_rightAdjoint k _ G a p q sp sq (restrict_forget k J q) dom)

end CatLib.TensorFunctor
