/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:39:57 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralRecognition
public import CatLib.TensorCategory.Equivariantization.Fusion
public import CatLib.TensorCategory.Equivariantization.RepLinear
public import CatLib.FusionCategory.Center.Fusion
import CatLib.FusionCategory.Grading.PrimeCentralRepresentation
import CatLib.FusionCategory.Pointed.BraidedTensorDefect

/-!
# Recognition by central invertible objects

When the acting group is abelian, its central representation functor is
determined up to monoidal isomorphism by the central lines it labels.
If there is at most one nontrivial central line, their labels are forced.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
open scoped FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Fintype G] [IsMulCommutative G]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]

local notation "E" => EquivariantObject G C
local notation "E'" => EquivariantObject G D
local notation "J" => RegularRep.functor k G C
local notation "K" => RegularRep.functor k G D

/-- For finite abelian groups it is enough to match the labelled central
lines. Coherence of the identification is then automatic. -/
theorem equivariantly_equivalent_iff_rep_iso :
    IsEquivariantlyEquivalent k G C D ↔
      ∃ (F : E ⥤ E') (_ : F.Monoidal) (_ : F.IsEquivalence), F.Linear k ∧
        ∀ i : SimpleClass (FDRep k G),
          Nonempty ((K).obj i.rep ≅ (FusionCenter.mapEquivalence F).obj ((J).obj i.rep)) := by
  rw [equivariantly_equivalent_iff_central]
  constructor
  · rintro ⟨F,m,q,l,e,_⟩
    exact ⟨F,m,q,l,fun i => ⟨e.app i.rep⟩⟩
  rintro ⟨F,m,q,l,same⟩
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let : NeZero (Fintype.card G : k) := ⟨by exact_mod_cast Fintype.card_pos.ne'⟩
  let := PointedFusionCategory.ofExisting k (FDRep k G)
    FiniteGroupRepresentations.pointed_of_commutative
  let : (FusionCenter.mapEquivalence F).Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨F,m,q,l,exists_monoidalIso_of_braided_simpleIso k (K) ((J) ⋙ FusionCenter.mapEquivalence F) same⟩

/-- If the equivariantization has at most one nontrivial central invertible
object up to isomorphism, the central representations of an abelian acting
group are intrinsic. -/
theorem tensor_equivalent_iff_of_central_uniqueness
    (unique : ∀ X Y : Center (E'), IsTensorInvertible X → IsTensorInvertible Y →
      ¬ Nonempty (X ≅ 𝟙_ (Center (E'))) → ¬ Nonempty (Y ≅ 𝟙_ (Center (E'))) →
      Nonempty (X ≅ Y)) :
    IsTensorEquivalent k (E) (E') ↔ IsEquivariantlyEquivalent k G C D := by
  refine ⟨?_, fun p => p.equivariantization⟩
  rintro ⟨F,m,lin,q⟩
  let := lin.additive
  let := lin.linear
  apply equivariantly_equivalent_iff_rep_iso.mpr
  refine ⟨F,m,q,lin.linear,?_⟩
  intro i
  let A := (J) ⋙ FusionCenter.mapEquivalence F
  change Nonempty ((K).obj i.rep ≅ A.obj i.rep)
  by_cases h : Nonempty (i.rep ≅ 𝟙_ (FDRep k G))
  · obtain ⟨e⟩ := h
    exact ⟨(K).mapIso e ≪≫ (Functor.Monoidal.εIso (K)).symm ≪≫
      Functor.Monoidal.εIso A ≪≫ A.mapIso e.symm⟩
  let : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have inv := FiniteGroupRepresentations.pointed_of_commutative i.rep inferInstance
  let f := (RegularRep.frame k G C).fullyFaithful (IsTensorCategory.unit_scalars (k := k) (C := C))
  let g := (RegularRep.frame k G D).fullyFaithful (IsTensorCategory.unit_scalars (k := k) (C := D))
  let fa : A.FullyFaithful := f.comp (Functor.FullyFaithful.ofFullyFaithful _)
  exact unique _ _ (inv.map (K)) (inv.map A)
    (fun ⟨e⟩ => h ⟨g.preimageIso (e ≪≫ Functor.Monoidal.εIso (K))⟩)
    (fun ⟨e⟩ => h ⟨fa.preimageIso (e ≪≫ Functor.Monoidal.εIso A)⟩)

end CatLib.EquivariantObject
