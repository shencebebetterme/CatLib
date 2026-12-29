/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The statement follows quantum-topology 4934c65,
Lemmas/TemperleyLieb/VerlindeCorrespondence.
-/
module

public import CatLib.TemperleyLieb.SlTwoRealization
public import CatLib.Models.SlTwo.QuantumComparison
public import CatLib.Models.SlTwo.WeylString

/-! # Jones–Wenzl projectors and tilting modules at positive level

The functor factors through the graded realization of the Jones–Wenzl
objects. We transport its natural binary tensor comparison through the Weyl
equivalence. The target tensor comes from the coproduct, including the
divided powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.TemperleyLieb
open CategoryTheory MonoidalCategory SlTwo QuantumSL2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {q : ℂˣ} {ℓ : ℕ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))

local notation "δ" => loopValue ℓ
local notation "C" => CategoryTheory.Quotient (karoubiNegligibleRel ℂ δ)
local notation "Q" => Quotient.functor (karoubiNegligibleRel ℂ δ)
local notation "P" a:max => jwKaroubi ℂ δ a
local notation "E" => Weyl.su2 h

/-- A functor on the original quotient, before any additive completion. -/
def tiltingFunctor : C ⥤ Tilting.Quotient q := slTwoFunctor ℓ ⋙ (E).inverse

instance : (tiltingFunctor h).Additive := by
  let : (E).functor.Additive := inferInstanceAs (Weyl.generators h).comparison.functor.Additive
  unfold tiltingFunctor
  infer_instance

instance : (tiltingFunctor h).Linear ℂ := by
  let : (E).functor.Linear ℂ := inferInstanceAs ((Weyl.generators h).comparison.functor.Linear ℂ)
  unfold tiltingFunctor
  infer_instance

def tiltingFullyFaithful : (tiltingFunctor h).FullyFaithful :=
  (slTwoFullyFaithful ℓ).comp (E).fullyFaithfulInverse

def tiltingIso (a : SlTwo.Weight ℓ) :
    (tiltingFunctor h).obj ((Q).obj (P a.val)) ≅ Weyl.simpleObject h a :=
  (E).inverse.mapIso (lineIso ℓ a ≪≫ (Weyl.lineIso h a).symm) ≪≫ (E).unitIso.symm.app _

/-- Reflect the natural comparison through the fully faithful Weyl functor. -/
def tiltingTensorIso [TensorStable (Tilting.qtrace q).relation] (pos : 0 < ℓ) :
    curriedTensorPre (tiltingFunctor h) ≅ curriedTensorPost (tiltingFunctor h) := by
  let T := tiltingFunctor h
  let e : T ⋙ (E).functor ≅ toSU2 ℓ :=
    Functor.associator (toSU2 ℓ) (E).inverse (E).functor ≪≫
      Functor.isoWhiskerLeft (toSU2 ℓ) (E).counitIso ≪≫ Functor.rightUnitor _
  let ff := ((E).fullyFaithfulFunctor.whiskeringRight (C)).whiskeringRight (C)
  exact ff.preimageIso
    ((((Functor.whiskeringLeft₂ (SU2 ℓ)).obj T).obj T).mapIso (Weyl.tensorComparison h pos).symm ≪≫
      curriedTensorPreFunctor.mapIso e ≪≫ su2TensorIso ℓ pos ≪≫
      curriedTensorPostFunctor.mapIso e.symm)

/-- Evaluate the natural comparison on arbitrary idempotent summands. -/
def tiltingTensor [TensorStable (Tilting.qtrace q).relation] (pos : 0 < ℓ)
    (U V : Idempotents.Karoubi (TLCat ℂ δ)) :
    (tiltingFunctor h).obj ((Q).obj (karoubiTensor U V)) ≅
      (tiltingFunctor h).obj ((Q).obj U) ⊗ (tiltingFunctor h).obj ((Q).obj V) :=
  (((tiltingTensorIso h pos).app ((Q).obj U)).app ((Q).obj V)).symm

/-- The Jones–Wenzl–Weyl correspondence. All denominators needed for
the divided actions in the open alcove are nonzero. -/
theorem exists_tilting_realization (pos : 0 < ℓ) :
    letI := Weyl.tensorStable h
    ∃ (F : C ⥤ Tilting.Quotient q) (_ : F.Additive), F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
      (∀ a : ℕ, ∀ ha : a ≤ ℓ,
        (∀ j : ℕ, 1 ≤ j → j ≤ a → quantumInteger ℂ q j ≠ 0) ∧
        Nonempty (F.obj ((Q).obj (P a)) ≅ Weyl.image h a (by omega))) ∧
      ∀ U V : Idempotents.Karoubi (TLCat ℂ δ),
        Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
          F.obj ((Q).obj U) ⊗ F.obj ((Q).obj V)) := by
  let := Weyl.tensorStable h
  exact ⟨tiltingFunctor h, inferInstance, inferInstance,
    (tiltingFullyFaithful h).full, (tiltingFullyFaithful h).faithful,
    fun a ha => ⟨Weyl.qint_ne_zero h (by omega), ⟨tiltingIso h ⟨a,by omega⟩⟩⟩,
    fun U V => ⟨tiltingTensor h pos U V⟩⟩

/-- The usual choice of quantum parameter q = s² = exp(πi/(ℓ+2)). -/
theorem primitive_of_square (s : ℂˣ)
    (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2))) :
    IsPrimitiveRoot (((s^2 : ℂˣ) : ℂ)^2) (ℓ+2) := by
  rw [IsPrimitiveRoot.iff_orderOf,Units.val_pow_eq_pow_val,hs]
  simpa using orderOf_weylParameter_sq (ℓ+2) (by omega)

end CatLib.TemperleyLieb
