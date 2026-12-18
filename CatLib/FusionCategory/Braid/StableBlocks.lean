/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:02:19 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Blocks

/-! # An invariant isotropic family gives group-theoreticality -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid.Blocks
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G A : Type u} [Field k] [IsAlgClosed k] [Group G]
    [CommGroup A] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

open Idempotents
attribute [local instance] centerRigid FusionCategory.center neutralCarriersFusion
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 450000

variable [CharZero k] [Fintype G] (B : Blocks γ A)
local notation "H" => γ.neutralRestriction
local notation "D" => γ.Component 1
local notation "E" => γ.neutralCarriers.FullSubcategory


omit [CharZero k] [Fintype G] in
theorem cut_ne (i : A) : B.cut i ≠ 0 := by
  intro h
  exact B.nz i (congrArg (fun f => f.f.hom) h)

omit [CharZero k] [Fintype G] in
theorem cut_value (i j : A) :
    (B.cut i ⊗ₘ B.cut j) ≫ (doubleBraiding ((H).obj B.object) ((H).obj B.object)).hom =
      (B.b i j : k) • (B.cut i ⊗ₘ B.cut j) := by
  apply Center.ext
  apply (γ.component k C 1).hom_ext
  change (B.p i ⊗ₘ B.p j) ≫ ((B.Y.2.β B.Y.1).hom ≫ (B.Y.2.β B.Y.1).hom) = _
  exact B.eigen i j

/-- An invariant isotropic subfamily with at least as many labels as
the dimension of the neutral component gives group-theoreticality. -/
theorem groupTheoretical (int : IsIntegralFusion (C := C) k)
    {I : Type*} [Fintype I] (a : I ↪ A)
    (stable : ∀ g, ∃ e : Equiv.Perm I, ∀ i, B.perm g (a i) = a (e i))
    (iso : ∀ i j, B.b (a i) (a j) = 1)
    (size : γ.neutralClasses.fpDim ≤ Fintype.card I) :
    IsGroupTheoreticalFusion k C := by
  let q : B.object ⟶ B.object := γ.neutralCarriers.homMk (B.projector a stable)
  have idem : q ≫ q = q := γ.neutralCarriers.hom_ext (B.projector_idem a stable)
  obtain ⟨W,j,s,js,sj⟩ := IsIdempotentComplete.idempotents_split B.object q idem
  let := BraidedFusionCategory.ofExisting k (Center D)
  let u := (H).map j
  let v := (H).map s
  have uv : u ≫ v = 𝟙 _ := by unfold u v; rw [← Functor.map_comp,js,(H).map_id]
  have vu : v ≫ u = (H).map q := by unfold u v; rw [← Functor.map_comp,sj]
  have sum : v ≫ u = ∑ i, B.cut (a i) := by
    rw [vu]
    let F := Center.forget (D) ⋙ (γ.component k C 1).ι
    apply F.map_injective
    rw [F.map_sum]
    rfl
  have sym : Centralizes ((H).obj W) ((H).obj W) := by
    apply isotropic_image (k := k) u v uv _ sum
    intro i l
    rw [B.cut_value,iso,Units.val_one,one_smul]
  apply γ.groupTheoretical_of_neutral int W sym
  apply test_rows (isMugerNondegenerate_center k) B.cut B.cut_ne
    (fun i l => B.b i l) B.sep B.cut_value a u v _ _ sym
  · intro i
    rw [vu]
    apply Center.ext
    exact (γ.component k C 1).hom_ext (B.fix a i)
  · rw [globalFPDim_center,γ.globalFPDim_neutral_eq]
    exact pow_le_pow_left₀ γ.neutralClasses.fpDim_pos.le size _

end CatLib.DiagonalBraid.Blocks
