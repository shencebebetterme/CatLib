/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:30:25 +08:00
-/
module

public import CatLib.Models.SlTwo.QuantumParameter
public import CatLib.Models.SlTwo.QuantumMonoidal
public import CatLib.TemperleyLieb.StrandPairing
public import CatLib.TemperleyLieb.AdditiveCompletion
public import CatLib.HopfAlgebra.Quantum.SL2.StandardPairing
public import CatLib.CategoryTheory.Monoidal.KaroubiInclusion
public import CatLib.CategoryTheory.Monoidal.Duality.SelfPairing

/-! # The loop sign obstructs a strong monoidal Jones–Wenzl comparison

The unoriented strand has loop value δ, whereas the fundamental quantum
module has self-pairing loop value −[2]. This is independent of any
pivotal structure. It rules out a label-preserving linear strong
monoidal functor at the standard positive-loop specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.TemperleyLieb
open CategoryTheory MonoidalCategory QuantumSL2 SlTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Loop

variable {k : Type} [Field k] {q : kˣ} {ℓ : ℕ} (h : IsPrimitiveRoot ((q : k)^2) (ℓ+2))
    [TensorStable (Tilting.qtrace q).relation]
local notation "D" => Tilting.Quotient q
local notation "P" => Tilting.project q

/-- A necessary parameter relation, over any field admitting the given root. -/
theorem quantum_loop_constraint (pos : 0 < ℓ) {δ : k}
    (F : TLCat k δ ⥤ D) [F.Linear k] [F.Monoidal]
    (e : F.obj (TLCat.obj k δ 1) ≅ Weyl.simpleObject h ⟨1,by omega⟩) :
    δ = -quantumInteger k q 2 := by
  obtain ⟨p,hp⟩ := SelfPairing.map F (strandPairing k δ) δ (strandPairing_loop k δ)
  let r := Weyl.fundamentalPairing h pos
  have hr := Weyl.fundamentalPairing_loop h pos
  obtain ⟨p',hp'⟩ := SelfPairing.transport e p
  obtain ⟨r',hr'⟩ := SelfPairing.transport ((P).mapIso (Weyl.oneIso h)).symm r
  have E := SelfPairing.loop_eq p' r' ((Weyl.generators h).scalar_end ⟨1,by omega⟩)
  have nz : 𝟙 (𝟙_ (D)) ≠ 0 := by
    let e₀ : Weyl.simpleObject h 0 ≅ 𝟙_ (D) := (P).mapIso (Weyl.zeroIso h)
    let : Simple (𝟙_ (D)) := Simple.of_iso e₀.symm
    exact id_nonzero _
  exact smul_left_injective k nz ((hp'.trans hp).symm.trans (E.trans (hr'.trans hr)))

end Loop

variable {ℓ : ℕ} {q : ℂˣ}
local notation "A" => Idempotents.toKaroubi
local notation "δ" => loopValue ℓ
local notation "C" => CategoryTheory.Quotient (karoubiNegligibleRel ℂ δ)
local notation "Q" => Quotient.functor (karoubiNegligibleRel ℂ δ)

/-- The positive real loop value equals [2] at the book's parameter. -/
theorem loopValue_eq_qint (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2))) :
    loopValue ℓ = quantumInteger ℂ q 2 := by
  exact (Weyl.quantumInteger_two h hq).symm

variable (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2)) [TensorStable (Tilting.qtrace q).relation]

/-- The one-strand condition descends from diagrams to the quotient. -/
theorem loop_constraint_of_strand (pos : 0 < ℓ)
    (F : C ⥤ Tilting.Quotient q) [F.Linear ℂ] [F.Monoidal]
    (e : F.obj ((Q).obj (jwKaroubi ℂ δ 1)) ≅ Weyl.simpleObject h ⟨1,by omega⟩) :
    loopValue ℓ = -quantumInteger ℂ q 2 := by
  rw [jwKaroubi_one] at e
  exact quantum_loop_constraint h pos ((A) (TLCat ℂ δ) ⋙ (Q) ⋙ F) e

/-- No linear strong monoidal functor from the positive-loop quotient
can send the single strand to the Weyl object of highest weight one. -/
theorem not_monoidal_of_strand (pos : 0 < ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2)))
    (F : C ⥤ Tilting.Quotient q) [F.Linear ℂ]
    (e : F.obj ((Q).obj (jwKaroubi ℂ δ 1)) ≅ Weyl.simpleObject h ⟨1,by omega⟩) :
    ¬ Nonempty F.Monoidal := by
  rintro ⟨m⟩
  have s := loop_constraint_of_strand h pos F e
  rw [loopValue_eq_qint h hq] at s
  have z : quantumInteger ℂ q 2 ≠ 0 := by
    simpa using Weyl.qint_ne_zero h (m := 2) (by omega) 2 (by decide) le_rfl
  exact z (CharZero.eq_neg_self_iff.mp s)

theorem tiltingFunctor_not_monoidal (pos : 0 < ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2))) :
    ¬ Nonempty (tiltingFunctor h).Monoidal :=
  not_monoidal_of_strand h pos hq _ (tiltingIso h ⟨1,by omega⟩)

/-- Transport the tensorator so the given restriction isomorphism is monoidal. -/
theorem tiltingRestriction_monoidal [(tiltingEquivalence h).functor.Monoidal] :
    ∃ _ : (tiltingFunctor h).Monoidal, (tiltingRestriction h).hom.IsMonoidal :=
  ⟨Functor.Monoidal.transport (tiltingRestriction h),
    Functor.Monoidal.natTransIsMonoidal_of_transport (tiltingRestriction h)⟩

/-- Restrict a strong monoidal comparison along the singleton inclusion. -/
theorem tiltingFunctor_monoidal_of_equivalence
    (t : Nonempty (tiltingEquivalence h).functor.Monoidal) :
    Nonempty (tiltingFunctor h).Monoidal := by
  obtain ⟨m⟩ := t
  exact ⟨(tiltingRestriction_monoidal h).choose⟩

/-- Passing to the additive and idempotent completion does not remove
the sign obstruction. -/
theorem tiltingEquivalence_not_monoidal (pos : 0 < ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2))) :
    ¬ Nonempty (tiltingEquivalence h).functor.Monoidal :=
  fun t => tiltingFunctor_not_monoidal h pos hq (tiltingFunctor_monoidal_of_equivalence h t)

/-- The positive-loop strand also cannot map monoidally to the generating
line of the recoupling model. Indeed, composing with the principal tilting
equivalence would give the forbidden functor above. -/
theorem not_monoidal_of_spinHalf (pos : 0 < ℓ) (F : C ⥤ SU2 ℓ) [F.Linear ℂ]
    (e : F.obj ((Q).obj (jwKaroubi ℂ δ 1)) ≅ SU2.line ℓ ⟨1,by omega⟩) :
    ¬ Nonempty F.Monoidal := by
  rintro ⟨m⟩
  let h := Weyl.principal_primitive ℓ
  let := Weyl.tensorStable h
  let E := Weyl.su2 h
  let : E.functor.Monoidal := (Weyl.su2_monoidal h pos (Weyl.principal_val ℓ)).some
  let : E.functor.Linear ℂ := inferInstanceAs ((Weyl.generators h).comparison.functor.Linear ℂ)
  let := E.inverseMonoidal
  exact not_monoidal_of_strand h pos (Weyl.principal_val ℓ) (F ⋙ E.inverse)
    (E.inverse.mapIso (e ≪≫ (Weyl.lineIso h ⟨1,by omega⟩).symm) ≪≫ E.unitIso.symm.app _)
    ⟨inferInstance⟩

theorem toSU2_not_monoidal (pos : 0 < ℓ) : ¬ Nonempty (toSU2 ℓ).Monoidal := by
  let : (toSU2 ℓ).Linear ℂ := inferInstanceAs ((slTwoFunctor ℓ).Linear ℂ)
  exact not_monoidal_of_spinHalf pos _ (lineIso ℓ ⟨1,by omega⟩)

theorem su2Equivalence_not_monoidal (pos : 0 < ℓ) :
    ¬ Nonempty (su2Equivalence ℓ).functor.Monoidal := by
  rintro ⟨m⟩
  exact not_monoidal_of_spinHalf pos (Mat_.embedding (C) ⋙ (su2Equivalence ℓ).functor)
    ((su2Restriction ℓ).app _ ≪≫ lineIso ℓ ⟨1,by omega⟩) ⟨inferInstance⟩

end CatLib.TemperleyLieb
