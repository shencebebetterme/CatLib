/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:38:13 +08:00
-/
module

public import CatLib.Models.SlTwo.Pieri
public import CatLib.CategoryTheory.Semisimple.SchurEquivalence
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.TensorCategory.ExactPairingRetract
public import CatLib.TensorCategory.TensorPower
public import CatLib.TensorCategory.Basic

/-! # Rigidity from the type A₁ tensor graph

Following the ascending path from the unit exhibits the simple at
weight `a` as a retract of the fundamental tensor power of degree `a`.
Consequently duals of the fundamental object suffice for rigidity.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Pieri
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {C : Type*} [Category.{0} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {ℓ : ℕ} {d : SchurGenerators k (Weight ℓ) C}
    {V : C} {pos : 0 < ℓ} (r : Pieri d V pos)

include r in
/-- The highest weight summand of a tensor power in the alcove. -/
theorem retract_power (a : Weight ℓ) :
    Nonempty (Retract (d.obj a) (tensorPowerObject V a.val)) := by
  obtain ⟨n,hn⟩ := a
  induction n with
  | zero => exact ⟨Retract.ofIso r.zero.some⟩
  | succ n ih =>
    let b : Weight ℓ := ⟨n,by omega⟩
    obtain ⟨B,hB,_⟩ := (d.decomposed (d.obj b ⊗ V)).some.exists_bicone_of_finrank
      d.homOrthogonal d.scalar_end d.generator_id_ne_zero
      (fun c => c.val = b.val + 1 ∨ c.val + 1 = b.val) (fun c => r.step c b)
    let j : {c : Weight ℓ // c.val = b.val + 1 ∨ c.val + 1 = b.val} :=
      ⟨⟨n+1,hn⟩, Or.inl rfl⟩
    let u : Retract (d.obj j.val) B.pt := ⟨B.ι j, B.π j, bicone_ι_π_self B j⟩
    let v := (ih b.isLt).some.map (tensorRight V)
    exact ⟨((u.trans (Retract.ofIso (eqToIso hB))).trans v).trans
      (Retract.ofIso (tensorPowerShift V n))⟩

variable [HasFiniteBiproducts C] [HasRightDual V] [HasLeftDual V]

include r in
theorem simple_duals (S : C) [Simple S] :
    Nonempty (HasRightDual S) ∧ Nonempty (HasLeftDual S) := by
  let := d.additiveAbelian
  obtain ⟨a,⟨e⟩⟩ := d.exists_iso_simple S
  let i := (Retract.ofIso e.symm).trans (r.retract_power a).some
  have pow (n : ℕ) : Nonempty (HasRightDual (tensorPowerObject V n)) ∧
      Nonempty (HasLeftDual (tensorPowerObject V n)) := by
    induction n with
    | zero => rw [tensorPowerObject]; exact ⟨⟨inferInstance⟩,⟨inferInstance⟩⟩
    | succ n ih =>
      obtain ⟨⟨_⟩,⟨_⟩⟩ := ih
      rw [tensorPowerObject]
      exact ⟨⟨hasRightDualTensor⟩,⟨hasLeftDualTensor⟩⟩
  obtain ⟨⟨_⟩,⟨_⟩⟩ := pow a.val
  exact ⟨HasRightDual.nonempty_of_retract i.i i.r i.retract,
    HasLeftDual.nonempty_of_retract i.i i.r i.retract⟩

variable [MonoidalPreadditive C]

/-- Extend duals along the tensor graph and then over finite sums. -/
@[instance_reducible] def rigidCategory : RigidCategory C := by
  letI := d.additiveAbelian
  refine { rightDual := fun X => Classical.choice ?_, leftDual := fun X => Classical.choice ?_ }
  · obtain ⟨n,U,hU,⟨e⟩⟩ := d.additiveSemisimple X
    let (j : Fin n) : HasRightDual (U j) := (r.simple_duals (U j)).1.some
    exact ⟨hasRightDualOfBiproduct U e⟩
  · obtain ⟨n,U,hU,⟨e⟩⟩ := d.additiveSemisimple X
    let (j : Fin n) : HasLeftDual (U j) := (r.simple_duals (U j)).2.some
    exact ⟨hasLeftDualOfBiproduct U e⟩

/-- The type A₁ Pieri rule and duals of the fundamental object give a
fusion category for the specified tensor product. -/
@[instance_reducible] def fusionCategory [MonoidalLinear k C] : FusionCategory k C := by
  letI := d.additiveAbelian
  letI := r.rigidCategory
  letI : IsFusionCategory k C :=
    { d.additiveFiniteAbelian, (inferInstance : MonoidalLinear k C) with
      semisimple := d.additiveSemisimple
      unit_scalars := bijective_algebraMap_end_of_iso r.zero.some (d.scalars 0) }
  exact FusionCategory.ofExisting k C

end CatLib.SlTwo.Pieri
