/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:18:26 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.SimpleClass

/-! # Projecting normal left coideals to simple double summands -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open CategoryTheory Coalgebra FiniteModuleRep HopfAlgebra IntegralPairing QuantumDouble MonoidalCategory FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {𝕜 H : Type u} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Ring H] [HopfAlgebra 𝕜 H] [FiniteDimensional 𝕜 H]
    [IsSemisimpleRing H] [Fintype (SimpleClass (FiniteModuleRep 𝕜 H))]
local notation "C" => FiniteModuleRep 𝕜 H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance piecesFusion : FusionCategory 𝕜 (C) := semisimpleFusion 𝕜 H
local notation "K" => fusionMatrixAlgebra («C» := FiniteModuleRep 𝕜 H) 𝕜
local notation "D" => Center (C)
attribute [local instance] FusionCenter.centerRigid
local instance piecesCenter : FusionCategory 𝕜 (D) := FusionCategory.center 𝕜 (C)
local notation "F" => QuantumDouble.fiber 𝕜 H
local notation "I" => SimpleClass (D)
local notation "R" => GrothendieckRing (C)

variable {W : Center (FiniteModuleRep 𝕜 H)} (p : W.1 ⟶ 𝟙_ (FiniteModuleRep 𝕜 H))

def selector (i : I) : reconstructed 𝕜 H :=
  CategoryTheory.End.of {
    app X := (F).map ((simpleSupportProjector 𝕜 (· = i)).app X)
    naturality := by
      intro X Y f
      rw [← Functor.map_comp,← Functor.map_comp]
      exact congrArg (F).map ((simpleSupportProjector 𝕜 (· = i)).naturality f) }

theorem selected (comm : IsMulCommutative (R)) (i : I) (z : W.1.V) :
    classMap p (((selector i).asHom.app W).hom z) ∈ piece i := by
  let q := (piece i).mkQ ∘ₗ classMap p ∘ₗ ((selector i).asHom.app W).hom
  have e : ModuleCat.ofHom q = 0 := by
    apply Semisimple.map_ext_simple (F) (IsMultifusionCategory.semisimple (k := 𝕜) W)
    intro j f
    rw [Limits.comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (piece i).mkQ (classMap p
      ((f ≫ (simpleSupportProjector 𝕜 (· = i)).app W).f.hom.hom x)) = 0
    rw [comp_simpleSupportProjector (· = i) j f]
    split
    next h =>
      subst j
      exact (congrArg (piece i).mkQ (classMap_natural p f x)).trans
        ((Submodule.Quotient.mk_eq_zero _).mpr (classMap_mem comm i _ _))
    next =>
      change (piece i).mkQ (classMap p 0) = 0
      rw [map_zero,map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (congrArg (fun g => ModuleCat.Hom.hom g z) e)

variable [Fintype (SimpleClass (Center (FiniteModuleRep 𝕜 H)))]

omit [Fintype (SimpleClass (FiniteModuleRep 𝕜 H))] in
theorem total (z : W.1.V) :
    ∑ i : I, classMap p (((selector i).asHom.app W).hom z) = classMap p z := by
  have w : ∑ i : I, (simpleSupportProjector 𝕜 (· = i)).app W = 𝟙 W := by
    apply Semisimple.map_ext_simple (𝟭 (D)) (IsMultifusionCategory.semisimple (k := 𝕜) W)
    intro j f
    change f ≫ _ = f ≫ 𝟙 W
    rw [Preadditive.comp_sum,Category.comp_id]
    simp_rw [fun i : I => comp_simpleSupportProjector (· = i) j f]
    simp
  have e : ∑ i : I, ((selector i).asHom.app W).hom = LinearMap.id := by
    let u : (W ⟶ W) →ₗ[𝕜] Module.End 𝕜 W.1.V :=
      { toFun := fun f => f.f.hom.hom
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (map_sum u _ _).symm.trans (congrArg u w)
  rw [← map_sum]
  exact congrArg (classMap p) ((LinearMap.sum_apply _ _ _).symm.trans (DFunLike.congr_fun e z))

/-- Normal coideals decompose into the same simple summands as H. -/
theorem decompose (comm : IsMulCommutative (R)) {V : Submodule 𝕜 H} (h : Normal V)
    (x : H) (hx : x ∈ V) :
    ∃ y : I → H, (∑ i, y i) = x ∧ ∀ i, y i ∈ piece i ∧ (y i ≠ 0 → piece i ≤ V) := by
  obtain ⟨Z,q,_,onto⟩ := exists_classMap (k := 𝕜) (H := H)
  obtain ⟨z,rfl⟩ := onto x
  let y (i : I) := classMap q (((selector i).asHom.app Z).hom z)
  refine ⟨y,total q z,fun i => ⟨selected q comm i z,fun nz => ?_⟩⟩
  have k : y i ∈ piece i := selected q comm i z
  obtain ⟨t,ht⟩ := k
  apply contains_class i _ h (z := t)
  · exact fun w => nz (ht.symm.trans (by rw [w,map_zero]))
  rw [ht]
  exact h.double q hx (selector i)

omit [Fintype (SimpleClass (Center (FiniteModuleRep 𝕜 H)))] in
theorem Minimal.eq_piece (comm : IsMulCommutative (R)) {V : Submodule 𝕜 H} (h : Minimal V) :
    ∃ i : I, V = piece i := by
  let := SimpleClass.fintype 𝕜 (D)
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2.1
  obtain ⟨y,e,t⟩ := decompose comm h.1 x hx
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ nx : ∑ i, y i ≠ 0)
  have nz : piece i ≠ ⊥ := fun b => hi (Submodule.mem_bot 𝕜 |>.mp (b ▸ (t i).1))
  exact ⟨i,(h.2.2 _ (piece_minimal i nz).1 nz ((t i).2 hi)).symm⟩

end CatLib.LeftCoideal
