/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:38:26 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Closure
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # Testing the Chevalley property on simple objects (EGNO 4.12.7)

Duality preserves simplicity because it reverses short exact sequences and
detects zero objects. Thus only tensor products need to be tested on simples.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory MonoidalPreadditive
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C]

/-- A contravariant exact operation detecting zero objects reflects simplicity.
Only the two end maps of the reversed sequence enter the proof. -/
private theorem simple_of_simple_dual (D : C → C)
    (zero : ∀ X, IsZero X ↔ IsZero (D X))
    (rev : ∀ S : ShortComplex C, S.ShortExact →
      ∃ (f : D S.X₃ ⟶ D S.X₂) (g : D S.X₂ ⟶ D S.X₁) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact)
    (X : C) [Simple (D X)] : Simple X := by
  refine ⟨fun {Y} i mi => ⟨?_, ?_⟩⟩
  · intro hi h
    exact Simple.not_isZero (D X) ((zero X).mp (IsZero.of_epi_eq_zero i h))
  · intro hi
    have hs := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
      mi (inferInstanceAs (Epi (cokernel.π i)))
    have dual := rev _ hs
    dsimp only [ShortComplex.cokernelSequence] at dual
    obtain ⟨f, g, w, hfg⟩ := dual
    have : Mono f := hfg.mono_f
    have : Epi g := hfg.epi_g
    have nz : g ≠ 0 := fun h => hi (((zero Y).mpr (IsZero.of_epi_eq_zero g h)).eq_zero_of_src i)
    have : IsIso g := isIso_of_epi_of_nonzero nz
    have hf : f = 0 := (cancel_mono g).mp (by rw [w, zero_comp]; rfl)
    have z := (zero (cokernel i)).mpr (IsZero.of_mono_eq_zero f hf)
    have : Epi i := Preadditive.epi_of_cokernel_zero (z.eq_zero_of_tgt _)
    exact isIso_of_mono_of_epi i

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- In a dual pair, either object is zero exactly when the other one is zero. -/
theorem isZero_iff_of_exactPairing (X Y : C) [ExactPairing X Y] : IsZero X ↔ IsZero Y := by
  constructor
  · intro z
    have h : η_ X Y = 0 := ((tensorRight Y).map_isZero z).eq_zero_of_tgt _
    rw [IsZero.iff_id_eq_zero]
    simpa [h] using congrArg (fun f => (ρ_ Y).inv ≫ f ≫ (λ_ Y).hom)
      (ExactPairing.coevaluation_evaluation X Y).symm
  · intro z
    by_contra hx
    rw [IsZero.iff_id_eq_zero] at hx
    exact (exactPairing_maps_ne_zero X Y hx).1 (((tensorLeft X).map_isZero z).eq_zero_of_tgt _)

/-- To prove closure under tensor products of finite sums of simples, it suffices
to test the products `X ⊗ Y` of simple objects. -/
theorem IsFiniteSemisimple.tensor {X Y : C}
    (hX : IsFiniteSemisimple X) (hY : IsFiniteSemisimple Y)
    (test : ∀ (A B : C), Simple A → Simple B → IsFiniteSemisimple (A ⊗ B)) :
    IsFiniteSemisimple (X ⊗ Y) := by
  obtain ⟨m, A, hA, ⟨e⟩⟩ := hX
  obtain ⟨n, B, hB, ⟨f⟩⟩ := hY
  apply IsFiniteSemisimple.of_iso _ (whiskerRightIso e Y ≪≫ rightDistributor A Y)
  refine IsFiniteSemisimple.biproduct _ fun i => ?_
  apply IsFiniteSemisimple.of_iso _ (whiskerLeftIso (A i) f ≪≫ leftDistributor (A i) B)
  exact IsFiniteSemisimple.biproduct _ fun j => test _ _ (hA i) (hB j)

variable (k : Type*) [Field k] [Linear k C]
include k

section
variable [MultiringCategory k C]
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- A chosen left dual of a simple object is simple when right duals exist. -/
theorem simple_leftDual_of_simple [RightRigidCategory C] (X : C) [HasLeftDual X] [Simple X] :
    Simple (ᘁX : C) := by
  have : Simple ((ᘁX : C)ᘁ : C) :=
    Simple.of_iso (rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact
      (HasLeftDual.exact (Y := X)))
  refine simple_of_simple_dual (fun Y => (Yᘁ : C))
    (fun Y => isZero_iff_of_exactPairing Y (Yᘁ : C)) ?_ (ᘁX : C)
  intro S hs
  have h := rightDual_shortExact k S hs
  exact ⟨_, _, _, h⟩

/-- A chosen right dual of a simple object is simple when left duals exist. -/
theorem simple_rightDual_of_simple [LeftRigidCategory C] (X : C) [HasRightDual X] [Simple X] :
    Simple (Xᘁ : C) := by
  have : Simple (ᘁ(Xᘁ : C) : C) :=
    Simple.of_iso (leftDualIso (LeftRigidCategory.leftDual (Xᘁ : C)).exact
      (HasRightDual.exact (X := X)))
  refine simple_of_simple_dual (fun Y => (ᘁY : C))
    (fun Y => (isZero_iff_of_exactPairing (ᘁY : C) Y).symm) ?_ (Xᘁ : C)
  intro S hs
  have h := leftDual_shortExact k S hs
  exact ⟨_, _, _, h⟩

/-- Both duals of a finite direct sum of simples are finite direct sums of simples. -/
theorem IsFiniteSemisimple.duals [RigidCategory C] {X : C} (h : IsFiniteSemisimple X) :
    IsFiniteSemisimple (ᘁX : C) ∧ IsFiniteSemisimple (Xᘁ : C) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := h
  let l := hasLeftDualOfBiproduct V e
  let r := hasRightDualOfBiproduct V e
  refine ⟨⟨n, fun i => ᘁ(V i), ?_, ⟨leftDualIso (LeftRigidCategory.leftDual X).exact l.exact⟩⟩,
    ⟨n, fun i => (V i)ᘁ, ?_, ⟨rightDualIso (RightRigidCategory.rightDual X).exact r.exact⟩⟩⟩
  · intro i
    let := hV i
    exact simple_leftDual_of_simple k (V i)
  · intro i
    let := hV i
    exact simple_rightDual_of_simple k (V i)

end

variable [RigidCategory C] [IsTensorCategory k C]

/-- EGNO 4.12.7. Semisimplicity of products of simple objects implies the
Chevalley property over any field, without a finiteness hypothesis on the set of simples. -/
theorem hasChevalleyProperty_of_simple_tensor
    (test : ∀ (A B : C), Simple A → Simple B → IsFiniteSemisimple (A ⊗ B)) :
    HasChevalleyProperty (C := C) := by
  let := RingCategory.simpleUnit (C := C) k
  exact ⟨IsFiniteSemisimple.of_simple _, fun V => IsFiniteSemisimple.biproduct V,
    fun sub hY => hY.subquotient (LocallyFinite.finite_length (k := k)) sub,
    fun hX hY => hX.tensor hY test, fun hX => hX.duals k⟩

/-- The Chevalley property is equivalent to the test on pairs of simple objects. -/
theorem hasChevalleyProperty_iff_simple_tensor :
    HasChevalleyProperty (C := C) ↔
      ∀ (A B : C), Simple A → Simple B → IsFiniteSemisimple (A ⊗ B) :=
  ⟨fun h A B _ _ => h.tensor (IsFiniteSemisimple.of_simple A) (IsFiniteSemisimple.of_simple B),
    hasChevalleyProperty_of_simple_tensor k⟩

end CatLib
