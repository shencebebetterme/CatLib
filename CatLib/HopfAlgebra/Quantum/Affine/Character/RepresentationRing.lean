/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:15:05 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Affine.Character.ScreeningSubring
public import CatLib.HopfAlgebra.Quantum.Affine.Character.TrivialModule
public import CatLib.HopfAlgebra.Quantum.Affine.Tensor.TensorCharacter

/-! # Multiplicativity of q-characters on the representation ring

The screening subring determines a product on virtual classes. Every tensor
action with the Drinfeld–Jimbo coproduct on Chevalley generators realizes that
product. In particular the resulting class does not depend on the action.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)

/-- Virtual multiplication via the screening subring. The additive structure
is definitionally the original Grothendieck group structure. -/
@[instance_reducible]
def RepGroup.commRing : CommRing (RepGroup C q) :=
  let e := qCharacterEquiv hfin hq
  letI : One (RepGroup C q) := ⟨e.symm 1⟩
  letI : Mul (RepGroup C q) := ⟨fun x y => e.symm (e x * e y)⟩
  letI : Pow (RepGroup C q) ℕ := ⟨fun x n => e.symm (e x ^ n)⟩
  letI : NatCast (RepGroup C q) := ⟨fun n => e.symm (n : screeningSubring C q)⟩
  letI : IntCast (RepGroup C q) := ⟨fun z => e.symm (z : screeningSubring C q)⟩
  Function.Injective.commRing e e.injective (map_zero e) (e.apply_symm_apply _) (map_add e)
    (fun _ _ => e.apply_symm_apply _) (map_neg e) (map_sub e) (map_nsmul e) (map_zsmul e)
    (fun _ _ => e.apply_symm_apply _) (fun _ => e.apply_symm_apply _)
    (fun _ => e.apply_symm_apply _)


/-- The q-character identifies virtual classes with the screening subring as a ring. -/
def qCharacterRingEquiv :
    letI := RepGroup.commRing hfin hq
    RepGroup C q ≃+* screeningSubring C q :=
  letI := RepGroup.commRing hfin hq
  let e := qCharacterEquiv hfin hq
  { e with map_mul' := fun _ _ => e.apply_symm_apply _ }

@[simp]
theorem qCharacterRingEquiv_of (V : TypeOneModule C q) :
    ↑(qCharacterRingEquiv hfin hq (RepGroup.of C q V)) = qCharacter C q V :=
  qCharacterEquiv_of hfin hq V

theorem RepGroup.of_trivial (V : TypeOneModule C q) (hv : IsTrivialModule C q V) :
    letI := commRing hfin hq
    RepGroup.of C q V = 1 := by
  let := commRing hfin hq
  apply (qCharacterRingEquiv hfin hq).injective
  rw [map_one]
  exact Subtype.ext ((qCharacterRingEquiv_of hfin hq V).trans (qCharacter_of_isTrivialModule hq V hv))

theorem RepGroup.of_tensor (hind : C.IsIndecomposable) (V W T : TypeOneModule C q)
    (h : IsTensorProduct C q V W T) :
    letI := commRing hfin hq
    RepGroup.of C q T = RepGroup.of C q V * RepGroup.of C q W := by
  let := commRing hfin hq
  apply (qCharacterRingEquiv hfin hq).injective
  rw [map_mul]
  apply Subtype.ext
  simpa only [Subring.coe_mul, qCharacterRingEquiv_of] using
    qCharacter_of_isTensorProduct hfin hind hq V W T h

end CatLib.QuantumGroup.QuantumAffine
