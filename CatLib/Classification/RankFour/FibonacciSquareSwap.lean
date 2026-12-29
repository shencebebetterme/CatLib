/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:11:35 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareAutomorphism
public import CatLib.FusionCategory.Finiteness.Pivotal
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # The nontrivial symmetry of a Fibonacci square

A nonidentity braided autoequivalence class must exchange the two
Fibonacci generators. This forces their twists to agree, and there is at
most one such class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.SquareFactors
open CategoryTheory MonoidalCategory BraidedAutEquivClass FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [BraidedCategory C] (P : SquareFactors C)
local notation "Aut" => LinearBraidedEquivalence ℂ C C

include P in
theorem unique_tensor_aut : Subsingleton (TensorIdentityAut C) := by
  let := P.uniquePivot
  let p := P.ribbon.some.toBraidingTwist.toPivotal
  exact ⟨fun a b => p.parameterize.injective (Subsingleton.elim _ _)⟩

theorem swap_of_ne_one (E : Aut) (ne : of E ≠ 1) :
    P.index 1 = SimpleClass.mapEquivalence E.equiv.functor (P.index 2) ∧
    P.index 2 = SimpleClass.mapEquivalence E.equiv.functor (P.index 1) := by
  rcases Sym2.eq_iff.mp (P.generators_eq (P.map E.equiv)) with ⟨a,b⟩|h
  · exfalso
    apply ne
    symm
    apply (of_eq_iff (F := LinearBraidedEquivalence.refl) (G := E)).mpr
    exact P.iso_of_fixed (F := E.equiv.functor)
      (eqToIso (congrArg SimpleClass.rep a) ≪≫ SimpleClass.mapRepIso _ _)
      (eqToIso (congrArg SimpleClass.rep b) ≪≫ SimpleClass.mapRepIso _ _)
  · exact h

include P in
theorem swap_mul_swap (E F : Aut) (e : of E ≠ 1) (f : of F ≠ 1) : of E * of F = 1 := by
  have a (J : Aut) (j : of J ≠ 1) : (P.index 1).rep ≅ J.equiv.functor.obj (P.index 2).rep :=
    eqToIso (congrArg SimpleClass.rep (P.swap_of_ne_one J j).1) ≪≫ SimpleClass.mapRepIso _ _
  have b (J : Aut) (j : of J ≠ 1) : (P.index 2).rep ≅ J.equiv.functor.obj (P.index 1).rep :=
    eqToIso (congrArg SimpleClass.rep (P.swap_of_ne_one J j).2) ≪≫ SimpleClass.mapRepIso _ _
  rw [of_mul]
  symm
  apply (of_eq_iff (F := LinearBraidedEquivalence.refl) (G := F.trans E)).mpr
  exact P.iso_of_fixed (F := (F.trans E).equiv.functor)
    (a E e ≪≫ E.equiv.functor.mapIso (b F f)) (b E e ≪≫ E.equiv.functor.mapIso (a F f))

include P in
theorem swap_unique (E F : BraidedAutEquivClass ℂ C) (e : E ≠ 1) (f : F ≠ 1) : E = F := by
  induction E using Quotient.inductionOn with | _ E =>
  induction F using Quotient.inductionOn with | _ F =>
  exact mul_left_cancel ((P.swap_mul_swap E E e e).trans (P.swap_mul_swap E F e f).symm)

theorem twists_of_swap (r : RibbonStructure C) (E : Aut) (e : of E ≠ 1) :
    twistScalar ℂ r (P.index 1) = twistScalar ℂ r (P.index 2) := by
  let := P.uniquePivot
  rw [(P.swap_of_ne_one E e).1]
  exact twistScalar_map_equivalence r r E.equiv (r.map_of_unique_pivot r E.equiv.functor) _

end CatLib.Fibonacci.SquareFactors
