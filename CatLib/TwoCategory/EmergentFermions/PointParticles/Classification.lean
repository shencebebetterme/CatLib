/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1608.
-/
module

public import CatLib.TensorCategory.Tannaka.DeligneClassification
public import CatLib.FusionCategory.Symmetric.DeligneConsequences
public import CatLib.TwoCategory.EmergentFermions.Supergroup.Fermionic
public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.FusionCategory.Dimension.TensorAdjunction

/-! # Recovering the group and parity of a symmetric fusion category

We work with the signed symmetry on finite-dimensional representations.
An equivalence with these representations recovers both the order of the
group and the distinction between ordinary and super fiber functors.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory
universe w v u

/-- A finite group with a distinguished central element of square one.
Trivial parity is allowed. -/
structure FiniteSupergroup where
  carrier : Type w
  [group : Group carrier]
  [finite : Finite carrier]
  parity : carrier
  central : parity ∈ Subgroup.center carrier
  square : parity ^ 2 = 1

attribute [instance] FiniteSupergroup.group FiniteSupergroup.finite

namespace FiniteSupergroup

instance (S : FiniteSupergroup) : Fact (S.parity ∈ Subgroup.center S.carrier) := ⟨S.central⟩
instance (S : FiniteSupergroup) : Fact (S.parity ^ 2 = 1) := ⟨S.square⟩

/-- Isomorphisms preserve the distinguished parity. -/
abbrev Iso (S T : FiniteSupergroup.{w}) :=
  {e : S.carrier ≃* T.carrier // e S.parity = T.parity}

variable (k : Type w) [Field k] [CharZero k]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- A linear braided presentation by the representations of a finite supergroup. -/
def Presents (S : FiniteSupergroup.{w}) : Prop :=
  Nonempty (LinearBraidedEquivalence k C (FDRep.Super k S.carrier S.parity))

end FiniteSupergroup

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u) [Category.{v} C] [FusionCategory k C] [SymmetricCategory C]

/-- Over an algebraically closed field of characteristic zero, the
representation-theoretic and fiber-functor Tannakian tests coincide. -/
theorem isTannakian_iff_finiteGroupRep :
    IsTannakian k C ↔ CategoryTheory.IsTannakian k C := by
  rw [isTannakian_iff_exists_fdRep k C]
  constructor
  · rintro ⟨G, g, fin, ⟨e⟩⟩
    exact ⟨G, g, fin, e.equiv, e.braided, e.linear⟩
  · rintro ⟨G, g, fin, e, b, h⟩
    have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
    exact ⟨G, g, fin, ⟨{ equiv := e, additive := inferInstanceAs e.symm.inverse.Additive }⟩⟩

namespace FiniteSupergroup

/-- The supergroup presentation exists in the universe of the ground field. -/
theorem exists_presents : ∃ S : FiniteSupergroup.{w}, S.Presents k C := by
  obtain ⟨G, g, fin, u, hu, sq, E⟩ := exists_super_rep_equivalence_over k C
  exact ⟨⟨G, u, Subgroup.mem_center_iff.mpr hu, by rw [pow_two, sq]⟩, E⟩

variable {k C} {S T : FiniteSupergroup.{w}}

/-- The parity is part of the reconstructed group, even when it is trivial. -/
theorem Presents.unique (h : S.Presents k C) (h' : T.Presents k C) : Nonempty (S.Iso T) := by
  obtain ⟨e, he⟩ := Tannaka.super_pair_unique k C
    S.parity (Subgroup.mem_center_iff.mp S.central) ((pow_two _).symm.trans S.square)
    T.parity (Subgroup.mem_center_iff.mp T.central) ((pow_two _).symm.trans T.square)
    h.some h'.some
  exact ⟨⟨e, he⟩⟩

/-- Ordinary fiber functors detect the triviality of the parity. -/
theorem Presents.parity_eq_one_iff (h : S.Presents k C) :
    S.parity = 1 ↔ IsTannakian k C := by
  rw [isTannakian_iff_finiteGroupRep]
  obtain ⟨e⟩ := h
  let E : C ≌ FDRep k S.carrier := e.equiv
  let : E.functor.Monoidal := e.braided.toMonoidal
  let : E.functor.Linear k := e.linear
  exact HigherCategory.EmergentFermions.eq_one_iff_isTannakian (hu := S.central)
    S.square E (fun X Y => Functor.LaxBraided.braided (F := e.equiv.functor) X Y)

/-- The parity correction does not affect Frobenius–Perron dimensions. -/
theorem Presents.order (h : S.Presents k C) :
    fusionGlobalFPDim (C := C) k = Nat.card S.carrier := by
  obtain ⟨e⟩ := h
  let E : C ≌ FDRep k S.carrier := e.equiv
  let : E.functor.Monoidal := e.braided.toMonoidal
  let : E.functor.Linear k := e.linear
  let : E.functor.Additive := e.additive
  exact (fusionGlobalFPDim_equivalence k E).trans (FiniteGroupRepresentations.globalFPDim k _)

end FiniteSupergroup
end CatLib
