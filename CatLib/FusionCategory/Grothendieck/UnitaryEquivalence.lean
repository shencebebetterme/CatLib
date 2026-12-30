/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:27:24 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.UnitaryRealization
public import CatLib.FusionCategory.Unitarity.Reutter
public import CatLib.FusionCategory.Unitarity.PseudoUnitary
public import CatLib.FusionCategory.Grothendieck.PseudoUnitaryClasses
public import CatLib.FusionCategory.Grothendieck.MarkedTable

/-! # Lifting a based tensor equivalence to a based unitary equivalence -/

@[expose] public section
namespace CatLib.FusionTable.UnitaryRealization
open CategoryTheory DaggerCategory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}
    (P Q : UnitaryRealization h)

theorem global_dimension :
    TensorCategory.globalDim ℂ P.C = (t.globalFPDim : ℂ) :=
  P.toRealization.pseudoUnitary_iff.mp (Unitary.pseudoUnitary P.C)

/-- Preserve the given labels by unitary isomorphisms, as well as lifting
both the functor and the monoidal structure. -/
theorem unitary_of_based (b : P.identification.BasedEquivalent Q.identification) :
    ∃ (G : P.C ⥤ Q.C) (_ : G.Monoidal), IsUnitaryMonoidalEquivalence G ∧
      ∀ i, ∃ u : G.obj (P.labels i).rep ≅ (Q.labels i).rep, dagger u.hom = u.inv := by
  obtain ⟨E,l,⟨m⟩,e⟩ := b
  let := Functor.additive_of_preserves_binary_products E.functor
  obtain ⟨G,mon,w,eq,add,lin,_,u,s⟩ := Unitary.replace_equivalence E.functor
  refine ⟨G,mon,⟨add,lin,eq,u,s⟩,fun i => ?_⟩
  obtain ⟨r⟩ := e i
  let := AdmitsLocallyFinite.ofExisting (C := Q.C) ℂ
  exact exists_unitary_iso_of_isCStarPositive PositiveDagger.cstarPositive
    ((w.app _).symm ≪≫ r)

end CatLib.FusionTable.UnitaryRealization
