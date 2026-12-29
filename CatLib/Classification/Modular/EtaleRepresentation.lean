/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:24:16 +08:00
-/
module

public import CatLib.Classification.Modular.EtaleDataAction
public import CatLib.Classification.Modular.EtaleOrbitCounts

/-! # The permutation representation on condensable algebras

Marked S and T automorphisms give exactly the same orbits as genuine
ribbon autoequivalences. On the toric code their action on the two
Lagrangians is faithful. Everywhere else through rank five it is trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure.IsModular
open CategoryTheory LowRankPointed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (m : r.IsModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5)

include m hi in
theorem autoToData_surjective : Function.Surjective (r.autoToData ℂ) :=
  fun e => (r.mem_range_autoToData e).mpr (e.lifts_of_rank_le_five m hi)

include m hi in
/-- In the pointed case every marked data automorphism has a unique
ribbon lift up to monoidal natural isomorphism. -/
def pointedAutoEquiv (pt : IsPointedTensorCategory (C := C)) :
    r.autoSubgroup ℂ ≃* ModularDataEquiv ℂ r r := by
  let := BraidedAutEquivClass.faithful_on_pointed_simples (k := ℂ) pt
  exact MulEquiv.ofBijective _ ⟨r.autoToData_injective, m.autoToData_surjective hi⟩

include lo in
/-- The permutation representation induced by transport of the
multiplicity vector. -/
def etaleRepresentation :
    ModularDataEquiv ℂ r r →* Equiv.Perm (CondensableAlgebraClass ℂ C) where
  toFun e := (e.etaleEquiv m hi).toEquiv
  map_one' := by
    change ((ModularDataEquiv.refl ℂ r).etaleEquiv m hi).toEquiv = _
    rw [ModularDataEquiv.etaleEquiv_refl m lo hi]
    rfl
  map_mul' e f := by
    change ((f.trans e).etaleEquiv m hi).toEquiv = _
    rw [f.etaleEquiv_trans m lo hi e]
    rfl

include m lo hi

theorem etaleRepresentation_autoToData (a : r.autoSubgroup ℂ)
    (x : CondensableAlgebraClass ℂ C) :
    m.etaleRepresentation lo hi (r.autoToData ℂ a) x = a • x := by
  apply ((r.autoToData ℂ a).etaleEquiv_eq_iff m lo hi _ _).mpr
  intro i
  rw [r.autoToData_labels]
  exact a.val.multiplicity_smul x i

theorem mem_ker_etaleRepresentation (e : ModularDataEquiv ℂ r r) :
    e ∈ (m.etaleRepresentation lo hi).ker ↔
      (Nat.card (CondensableAlgebraClass ℂ C) = 3 → e = 1) := by
  obtain ⟨a, rfl⟩ := m.autoToData_surjective hi e
  rw [MonoidHom.mem_ker]
  constructor
  · intro h three
    have fix (x : CondensableAlgebraClass ℂ C) : a • x = x := by
      rw [← m.etaleRepresentation_autoToData lo hi, h]
      rfl
    rw [(m.ribbon_condensable_kernel lo hi a).mp fix three, map_one]
  · intro h
    by_cases three : Nat.card (CondensableAlgebraClass ℂ C) = 3
    · rw [h three, map_one]
    apply Equiv.ext
    intro x
    rw [m.etaleRepresentation_autoToData lo hi]
    exact (m.ribbon_condensable_kernel lo hi a).mpr (fun u => (three u).elim) x

theorem etaleRepresentation_kernel :
    (m.etaleRepresentation lo hi).ker =
      if Nonempty (LinearBraidedEquivalence ℂ Label.toric.Model C) then ⊥ else ⊤ := by
  ext e
  rw [m.mem_ker_etaleRepresentation lo hi, m.card_etale_eq_three_iff lo hi]
  split <;> simp_all

theorem etaleData_orbit (x y : CondensableAlgebraClass ℂ C) :
    (∃ e : ModularDataEquiv ℂ r r, e.etaleEquiv m hi x = y) ↔
      (x = ⊥ ↔ y = ⊥) ∧ (x.TrivialTwist r ↔ y.TrivialTwist r) := by
  rw [← m.ribbon_condensable_orbit lo hi, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨a, rfl⟩ := m.autoToData_surjective hi e
    exact ⟨a, (m.etaleRepresentation_autoToData lo hi a x).symm.trans h⟩
  · rintro ⟨a, h⟩
    exact ⟨r.autoToData ℂ a, (m.etaleRepresentation_autoToData lo hi a x).trans h⟩

def etaleDataOrbitsEquiv :
    letI := MulAction.compHom (CondensableAlgebraClass ℂ C) (m.etaleRepresentation lo hi)
    MulAction.orbitRel.Quotient (ModularDataEquiv ℂ r r) (CondensableAlgebraClass ℂ C) ≃
      MulAction.orbitRel.Quotient (r.autoSubgroup ℂ) (CondensableAlgebraClass ℂ C) := by
  let := MulAction.compHom (CondensableAlgebraClass ℂ C) (m.etaleRepresentation lo hi)
  apply Quotient.congrRight
  intro x y
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact (m.etaleData_orbit lo hi y x).trans (m.ribbon_condensable_orbit lo hi y x).symm

theorem card_etaleData_orbits :
    letI := MulAction.compHom (CondensableAlgebraClass ℂ C) (m.etaleRepresentation lo hi)
    Nat.card (MulAction.orbitRel.Quotient (ModularDataEquiv ℂ r r)
      (CondensableAlgebraClass ℂ C)) =
      if (Toric.ribbonLabel 1).ribbon.EquivalentOver ℂ r then 3
      else if IsCompletelyAnisotropic ℂ C then 1 else 2 :=
  (Nat.card_congr (m.etaleDataOrbitsEquiv lo hi)).trans
    (m.card_ribbon_condensable_orbits lo hi)

end CatLib.RibbonStructure.IsModular
