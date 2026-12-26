/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:30:16 +08:00
-/
module

public import CatLib.QuantumTopology.Gray
public import CatLib.QuantumTopology.Presemisimple
public import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion

/-! # Prefusion for a CatLib Gray monoid

This comparison keeps objects, arrows and all 2-cells fixed. In particular
the cusp isomorphisms of the two duals are used without strictifying them.
-/

public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B]

theorem Gray.MonoidStructure.DualPair.isRightDual [Strict B] {G : Gray.MonoidStructure B}
    {X Y : B} (d : G.DualPair X Y) : G.semistrict.IsRightDual X Y :=
  ⟨d.ev, d.coev, ⟨d.zigIso⟩, ⟨d.zagIso⟩⟩

variable (k : Type*) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

include k in
theorem FinitePresemisimple.finite_simple [FinitePresemisimple k B] :
    Finite (Quot fun X Y : {X : B // Bicategory.IsSimple X} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  obtain ⟨n, D, hD, cover⟩ := finiteSimples (k := k) (B := B)
  refine Finite.of_surjective
    (fun i : Fin n => Quot.mk _ ⟨D i, (isSimple_iff k _).mpr (hD i)⟩) ?_
  intro q
  induction q using Quot.inductionOn with
  | _ X =>
    obtain ⟨i, e⟩ := cover X.1 ((isSimple_iff k _).mp X.2)
    exact ⟨i, Quot.sound e⟩

namespace Gray
variable [Strict B] {G : MonoidStructure B} {k}

/-- All the hypotheses used by the Douglas–Reutter prefusion calculus,
including the finiteness of the quotient by object equivalences. -/
theorem IsPrefusion.semistrict (h : Gray.IsPrefusion k G) : G.semistrict.IsPrefusion k := by
  let := h.finite
  refine {
    locallyLinear := LocallyFiniteSemisimple.bicategoryLocallyLinear k
    isPresemisimple := FinitePresemisimple.presemisimple k
    isFiniteSemisimpleCategory := LocallyFiniteSemisimple.homSemisimple k
    finite_simple := FinitePresemisimple.finite_simple k
    tensorLeft_map_add := ?_
    tensorLeft_map_smul := ?_
    tensorRight_map_add := ?_
    tensorRight_map_smul := ?_
    exists_isRightDual := ?_
    exists_isLeftDual := ?_
    isSimple_tensorUnit := (FinitePresemisimple.isSimple_iff k _).mpr h.simple }
  · intro A X Y f g α β
    let := h.linear.left_add A X Y
    exact ((leftTensor G A).mapFunctor X Y).map_add
  · intro A X Y f g r α
    let := h.linear.left_add A X Y
    let := h.linear.left_linear A X Y
    exact ((leftTensor G A).mapFunctor X Y).map_smul r α
  · intro A X Y f g α β
    let := h.linear.right_add A X Y
    exact ((rightTensor G A).mapFunctor X Y).map_add
  · intro A X Y f g r α
    let := h.linear.right_add A X Y
    let := h.linear.right_linear A X Y
    exact ((rightTensor G A).mapFunctor X Y).map_smul r α
  · intro X
    obtain ⟨Y, ⟨d⟩⟩ := h.rigid.right X
    exact ⟨Y, d.isRightDual⟩
  · intro X
    obtain ⟨Y, ⟨d⟩⟩ := h.rigid.left X
    exact ⟨Y, d.isRightDual⟩

end Gray
end CatLib.TwoCategory
