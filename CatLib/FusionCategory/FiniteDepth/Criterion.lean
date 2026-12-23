/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:35:09 +08:00
-/
module

public import CatLib.FusionCategory.FiniteDepth.SchurLevel
public import CatLib.CategoryTheory.Semisimple.EndRing

/-! # Detecting finite depth at a single inclusion of endomorphism rings -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A fully faithful linear functor identifies the endomorphism algebras. -/
def endAlgEquivOfFullyFaithful (k : Type*) [Field k]
    {H C : Type*} [Category* H] [Category* C] [Preadditive H] [Preadditive C]
    [Linear k H] [Linear k C] (J : H ⥤ C) [J.Additive] [J.Linear k] (ff : J.FullyFaithful) (X : H) :
    End X ≃ₐ[k] End (J.obj X) :=
  AlgEquiv.ofBijective
    { toFun := fun f => End.of (J.map f.asHom)
      map_zero' := End.ext (J.map_zero _ _)
      map_one' := End.ext (J.map_id _)
      map_add' := fun f g => End.ext J.map_add
      map_mul' := fun f g => End.ext (J.map_comp g.asHom f.asHom)
      commutes' := fun a => by
        apply End.ext
        change J.map (a • 𝟙 _) = a • 𝟙 _
        rw [J.map_smul,J.map_id] }
    ⟨fun _ _ h => End.ext (ff.map_injective (congrArg End.asHom h)),
      fun f => ⟨End.of (ff.preimage f.asHom),End.ext (ff.map_preimage _)⟩⟩

namespace FiniteDepth
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    {k I : Type} [Field k] [Preadditive C] [Linear k C] {X : C}

theorem System.end_power (D : System k I X) (n : ℕ) :
    FiniteDimensional k (End (tensorPowerObject X n)) ∧
      IsSemisimpleRing (End (tensorPowerObject X n)) := by
  let Y : Part X := ⟨tensorPowerObject X n,n,⟨Retract.refl _⟩⟩
  let J := Mat_.embedding (Part X)
  let e := (endAlgEquivOfFullyFaithful k (summand X).ι (summand X).fullyFaithfulι Y).symm.trans
    (endAlgEquivOfFullyFaithful k J (Functor.FullyFaithful.ofFullyFaithful _) Y)
  let := D.schur.abelian
  have := D.schur.locallyFinite
  have := LocallyFinite.hom_finite (k := k) (J.obj Y) (J.obj Y)
  have : FiniteDimensional k (End (J.obj Y)) := End.linearEquiv.symm.finiteDimensional
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv,
    e.toRingEquiv.isSemisimpleRing_iff.mpr ((D.schur.semisimple (J.obj Y)).end_semisimple k)⟩

variable (k) in
/-- A single full step above a finite semisimple level is necessary and
sufficient for finite depth. No choice of simple labels is needed in the test. -/
theorem system_iff [IsAlgClosed k] [IsIdempotentComplete C] [MonoidalPreadditive C]
    (r : Retract (𝟙_ C) X) :
    (∃ (I : Type) (_ : Finite I), Nonempty (System k I X)) ↔
      ∃ n, FiniteDimensional k (End (tensorPowerObject X n)) ∧
        IsSemisimpleRing (End (tensorPowerObject X n)) ∧ Full (stepProjection r n) := by
  constructor
  · rintro ⟨I,_,⟨D⟩⟩
    obtain ⟨n,h⟩ := D.eventually_full r
    exact ⟨n,(D.end_power n).1,(D.end_power n).2,h n le_rfl⟩
  · rintro ⟨n,_,_,h⟩
    obtain ⟨d⟩ := Level.exists_of_semisimple k (tensorPowerObject X n)
    exact ⟨Fin d.n,inferInstance,⟨d.system r h⟩⟩

end FiniteDepth
end CatLib
