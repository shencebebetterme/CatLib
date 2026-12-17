/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.BalancedTrace
public import CatLib.TensorCategory.Pivotal.PairMultiplicity

/-! # Computing quantum dimensions of balanced pairs by simple multiplicities

The comparison of a balanced lift with the natural lift acts by an involution.
The kernel of its difference from the identity counts positive intertwiners.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter
open PivotalPair
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C]

def simplePair (p : 𝟭 C ≅ doubleDual C) (i : SimpleClass C) : PivotalPair C := ⟨i.rep, p.app i.rep⟩

variable (p : 𝟭 C ≅ doubleDual C) (T : PivotalPair C)

section FixedSpaces
variable [IsMultifusionCategory k C]

private def ratio : T.obj ⟶ T.obj := T.lift.hom ≫ p.inv.app T.obj

omit [Abelian C] [MonoidalPreadditive C] in
private theorem ratio_lift : ratio p T ≫ p.hom.app T.obj = T.lift.hom := by simp [ratio]

omit [IsAlgClosed k] [CharZero k] in
private theorem hom_to_fixed (i : SimpleClass C) (f : i.rep ⟶ T.obj) :
    f ∈ homSpace k (simplePair p i) T ↔ f ≫ ratio p T = f := by
  change f ≫ T.lift.hom = p.hom.app i.rep ≫ (doubleDual C).map f ↔ _
  rw [← p.hom.naturality f]
  change f ≫ T.lift.hom = f ≫ p.hom.app T.obj ↔ _
  rw [← ratio_lift p T, ← Category.assoc, cancel_mono]

omit [IsAlgClosed k] [CharZero k] in
private theorem hom_from_fixed (i : SimpleClass C) (f : T.obj ⟶ i.rep) :
    f ∈ homSpace k T (simplePair p i) ↔ ratio p T ≫ f = f := by
  change f ≫ p.hom.app i.rep = T.lift.hom ≫ (doubleDual C).map f ↔ _
  rw [← ratio_lift p T, Category.assoc, ← p.hom.naturality f]
  change f ≫ p.hom.app i.rep = ratio p T ≫ f ≫ p.hom.app i.rep ↔ _
  rw [← Category.assoc, cancel_mono, eq_comm]

private def fixedIn (i : SimpleClass C) :
    homSpace k (simplePair p i) T ≃ₗ[k] (i.rep ⟶ kernel (ratio p T - 𝟙 T.obj)) where
  toFun f := kernel.lift _ f.1 (by
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]; exact (hom_to_fixed k p T i _).mp f.2)
  invFun g := ⟨g ≫ kernel.ι _, (hom_to_fixed k p T i _).mpr (by
    have h := kernel.condition (ratio p T - 𝟙 T.obj)
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
    rw [Category.assoc, h])⟩
  left_inv f := Subtype.ext (kernel.lift_ι _ _ _)
  right_inv g := (cancel_mono (kernel.ι _)).mp (kernel.lift_ι _ _ _)
  map_add' f g := (cancel_mono (kernel.ι _)).mp (by simp [Preadditive.add_comp])
  map_smul' r f := (cancel_mono (kernel.ι _)).mp (by simp [Linear.smul_comp])

private def fixedProj (h : ratio p T ≫ ratio p T = 𝟙 _) :
    T.obj ⟶ kernel (ratio p T - 𝟙 _) :=
  kernel.lift _ ((2 : k)⁻¹ • (𝟙 _ + ratio p T)) (by
    simp [Linear.smul_comp, Preadditive.comp_sub, Preadditive.add_comp, h, add_comm])

omit [IsAlgClosed k] [MonoidalPreadditive C] in
private theorem fixed_split (h : ratio p T ≫ ratio p T = 𝟙 _) :
    kernel.ι _ ≫ fixedProj k p T h = 𝟙 _ := by
  let j := kernel.ι (ratio p T - 𝟙 _)
  have fix : j ≫ ratio p T = j := by
    have eq := kernel.condition (ratio p T - 𝟙 T.obj)
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at eq
    exact eq
  apply (cancel_mono j).mp
  rw [Category.assoc, show fixedProj k p T h ≫ j = _ from kernel.lift_ι _ _ _,
    Linear.comp_smul, Preadditive.comp_add, Category.comp_id, fix, Category.id_comp]
  module

private def fixedOut (h : ratio p T ≫ ratio p T = 𝟙 _) (i : SimpleClass C) :
    homSpace k T (simplePair p i) ≃ₗ[k] (kernel (ratio p T - 𝟙 _) ⟶ i.rep) where
  toFun f := kernel.ι _ ≫ f.1
  invFun g := ⟨fixedProj k p T h ≫ g, (hom_from_fixed k p T i _).mpr (by
    have inv : ratio p T ≫ fixedProj k p T h = fixedProj k p T h := by
      apply (cancel_mono (kernel.ι _)).mp
      rw [Category.assoc, show fixedProj k p T h ≫ kernel.ι _ = _ from kernel.lift_ι _ _ _,
        Linear.comp_smul, Preadditive.comp_add, Category.comp_id, h, add_comm]
    rw [← Category.assoc, inv])⟩
  left_inv f := Subtype.ext (by
    change fixedProj k p T h ≫ kernel.ι _ ≫ f.1 = f.1
    rw [← Category.assoc, show fixedProj k p T h ≫ kernel.ι _ = _ from kernel.lift_ι _ _ _,
      Linear.smul_comp, Preadditive.add_comp, Category.id_comp, (hom_from_fixed k p T i _).mp f.2]
    module)
  right_inv g := by
    change kernel.ι _ ≫ fixedProj k p T h ≫ g = g
    rw [← Category.assoc, fixed_split k p T h, Category.id_comp]
  map_add' f g := Preadditive.comp_add _ _ _ _ _ _
  map_smul' r f := Linear.comp_smul _ _ _ _ r _

end FixedSpaces

variable [IsFusionCategory k C]
variable (hp : ∀ i : SimpleClass C, Balanced (p.app i.rep))
  (ht : ∀ f : T.obj ⟶ T.obj, leftQuantumTrace (f ≫ T.lift.hom) =
    leftQuantumTrace (rightAdjointMate f ≫ rightAdjointMate T.lift.inv))

omit [CharZero k] in
include k hp ht in
private theorem ratio_sq : ratio p T ≫ ratio p T = 𝟙 _ := by
  have e := balanced_ratio k p (fun i =>
    congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (hp i)) T.lift ht
  calc
    _ = ((p.app T.obj).hom ≫ T.lift.inv) ≫ ratio p T := e =≫ ratio p T
    _ = _ := by simp [ratio]

include hp ht in
theorem intertwiner_finrank_swap (i : SimpleClass C) :
    Module.finrank k (homSpace k (simplePair p i) T) = Module.finrank k (homSpace k T (simplePair p i)) :=
  (fixedIn k p T i).finrank_eq.trans ((simple_hom_finrank_swap k i.rep _).trans
    (fixedOut k p T (ratio_sq k p T hp ht) i).finrank_eq.symm)

include hp ht in
theorem dimension_eq_intertwiner_sum [Fintype (SimpleClass C)] :
    quantumDimension k T.lift.hom = ∑ i : SimpleClass C,
      ((2 : k) * Module.finrank k (homSpace k (simplePair p i) T) -
        Module.finrank k (i.rep ⟶ T.obj)) * quantumDimension k (p.hom.app i.rep) := by
  let h := ratio_sq k p T hp ht
  let j := kernel.ι (ratio p T - 𝟙 _)
  let r := fixedProj k p T h
  have decomp : T.lift.hom = (2 : k) • ((r ≫ j) ≫ p.hom.app T.obj) - (show T.obj ⟶ (doubleDual C).obj T.obj from p.hom.app T.obj) := by
    rw [← ratio_lift p T, show r ≫ j = _ from kernel.lift_ι _ _ _, Linear.smul_comp,
      Preadditive.add_comp, Category.id_comp]
    module
  have retract : quantumDimension k ((r ≫ j) ≫ p.hom.app T.obj) =
      quantumDimension k (p.hom.app (kernel (ratio p T - 𝟙 _))) := by
    unfold quantumDimension
    apply congrArg
    rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc, ← p.hom.naturality r,
      Functor.id_map, ← Category.assoc, show j ≫ r = 𝟙 _ from fixed_split k p T h, Category.id_comp]
  change quantumDimensionLinear k T.obj T.lift.hom = _
  rw [decomp, map_sub, map_smul]
  change 2 * quantumDimension k ((r ≫ j) ≫ p.hom.app T.obj) - quantumDimension k (p.hom.app T.obj) = _
  rw [retract, quantumDimension_natural_sum k p, quantumDimension_natural_sum k p,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(fixedIn k p T i).finrank_eq]
  ring

end CatLib.FusionCenter
