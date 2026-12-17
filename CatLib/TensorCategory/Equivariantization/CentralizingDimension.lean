/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:41:10 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.CentralizerImages
public import CatLib.TensorCategory.Equivariantization.RepresentationDimension

/-! # Intrinsic dimensions for the two equivariant center embeddings -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid FusionCategory.center
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [CategoricalGroupAction G (Center C)] [TensorGroupAction k G (Center C)]
local notation "T" => EquivariantObject G C
local notation "E" => EquivariantObject G (Center C)
attribute [local instance] FiniteGroupRepresentations.rigid
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000 in
/-- EGNO 8.23.13 from the commuting representation and equivariant-center embeddings.
The proof uses the intrinsic dimension of equivariantization and the categorical
centralizer formula. -/
theorem centerCategoricalDim_of_centralizing_embedding
    (J : FDRep k G ⥤ Center T) [J.Additive] [J.Linear k] [J.Monoidal] (jj : J.FullyFaithful)
    (F : E ⥤ Center T) [F.Additive] [F.Linear k] [F.Monoidal] (ff : F.FullyFaithful)
    (comm : ∀ V Z, Centralizes (J.obj V) (F.obj Z))
    (s : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass (Center T), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k t = (Fintype.card G : k)^2 * categoricalDimOfIso k s := by
  let := SimpleClass.fintype k (FDRep k G)
  let := SimpleClass.fintype k E
  obtain ⟨r⟩ : Nonempty (∀ i : SimpleClass (FDRep k G), i.rep ≅ (doubleDual _).obj i.rep) :=
    ⟨simpleDoubleDualIso k⟩
  obtain ⟨v⟩ : Nonempty (∀ i : SimpleClass E, i.rep ≅ (doubleDual _).obj i.rep) :=
    ⟨simpleDoubleDualIso k⟩
  exact (centerCategoricalDim_mul_images J jj F ff comm r v t).trans
    (rep_mul_categoricalDim (B := Center C) r v s)

end CatLib.EquivariantObject
