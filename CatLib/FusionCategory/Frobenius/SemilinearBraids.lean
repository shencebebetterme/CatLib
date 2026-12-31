/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:25:12 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.TraceBaseChange
public import CatLib.FusionCategory.Frobenius.MultiplicityBasis
public import CatLib.FusionCategory.Frobenius.BraidFunctor
public import CatLib.FusionCategory.Frobenius.BraidSpectrum

/-! # Braid actions through a common field of definition

We compare the action of every subgroup, with no condition on its
image. Naturality accounts for the chosen identification of the color.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Semisimple Module
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096

variable {K k I : Type*} [Field K] [Field k] [IsAlgClosed K] [IsAlgClosed k]
  {B C : Type*} [Category* B] [Category* C] [BraidedFusionCategory K B] [BraidedFusionCategory k C]
  (a : BraidedBaseChange K k B C)

open ArtinBraid BraidPadding

def actionOn (k : Type*) [Field k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (X S : C) (n : ℕ) : Representation k (GroupOn n) (S ⟶ word X n) :=
  braidMultiplicityAction k X S n

variable {X : B} {U : C} (x : U ≅ a.F.obj X) (n : ℕ)

def powerComparison : word U n ≅ a.F.obj (word X n) :=
  (⟨powerMap x.hom n,powerMap x.inv n,
    powerMap_retract ⟨x.hom,x.inv,x.hom_inv_id⟩ n,
    powerMap_retract ⟨x.inv,x.hom,x.inv_hom_id⟩ n⟩ : word U n ≅ word (a.F.obj X) n) ≪≫
    DiskMap.mapPowerIso a.F X n

omit [IsAlgClosed K] [IsAlgClosed k] in
theorem braid_naturality (g : GroupOn n) :
    a.F.map (move X g) ≫ (powerComparison a x n).inv =
      (powerComparison a x n).inv ≫ move U g := by
  let q := DiskMap.mapPowerIso a.F X n
  have e : q.hom ≫ a.F.map (move X g) = move (a.F.obj X) g ≫ q.hom :=
    DiskMap.move_square a.F X g
  apply (cancel_epi q.hom).mp
  change q.hom ≫ a.F.map _ ≫ q.inv ≫ powerMap x.inv n =
    q.hom ≫ (q.inv ≫ powerMap x.inv n) ≫ move U g
  rw [← Category.assoc,e,Category.assoc,q.hom_inv_id_assoc,Category.assoc,
    q.hom_inv_id_assoc,move_powerMap]

omit [IsAlgClosed k] in
include x in
theorem braid_entries (i : SimpleClass B) {T : C} (u : T ≅ a.F.obj i.rep)
    [Fintype I] [DecidableEq I] (b : Basis I K (i.rep ⟶ word X n)) :
    ∃ c : Basis I k (T ⟶ word U n), ∀ (g : GroupOn n) p q,
      LinearMap.toMatrix c c (actionOn k U T n g) p q =
        a.field (LinearMap.toMatrix b b (actionOn K X i.rep n g) p q) := by
  obtain ⟨c,hc,ce⟩ := extend_columns a i b
  let E := Linear.homCongr k u.symm (powerComparison a x n).symm
  refine ⟨c.map E,?_⟩
  intro g p q
  have e : actionOn k U T n g (E (c q)) =
      E (a.F.map (actionOn K X i.rep n g (b q))) := by
    rw [hc]
    change E (a.F.map (b q)) ≫ move U g = E (a.F.map (b q ≫ move X g))
    simp only [E,Linear.homCongr_apply,Iso.symm_inv,Iso.symm_hom]
    simp only [Category.assoc,Functor.map_comp,braid_naturality]
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.map_apply,
    e,Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,ce]

omit [IsAlgClosed k] in
include x in
theorem splitting_iff [CharZero K] [CharZero k] (i : SimpleClass B) {T : C}
    (u : T ≅ a.F.obj i.rep) {G : Type*} [Monoid G] (j : G →* GroupOn n) :
    (Representation.IsSemisimpleRepresentation ((actionOn K X i.rep n).comp j)) ↔
    Representation.IsSemisimpleRepresentation ((actionOn k U T n).comp j) := by
  let b := finBasis K (i.rep ⟶ word X n)
  obtain ⟨c,e⟩ := braid_entries a x n i u b
  exact matrix_base_change a.field _ _ b c (fun g => e (j g))

end CatLib.Frobenius.Fields
