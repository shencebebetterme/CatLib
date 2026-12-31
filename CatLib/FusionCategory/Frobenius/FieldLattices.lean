/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:32:56 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.SplitBraidDescent

/-! # Corollary 4.5 over algebraically closed fields of characteristic zero

The field, its embedding and the split braided form precede all choices of
word, palette and output. Each split word on the form and every other
realization over the same field has a full invariant projective lattice.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open ArtinBraid Representation Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096

open ColoredBraid
universe u v

variable (k : Type*) [Field k] (C : Type*) [Category* C] [BraidedFusionCategory k C]

def UniformLattices : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : NumberField R) (_ : Algebra R k) (M : BraidedModel R k C),
    (∀ {I : Type u} [Finite I] {n : ℕ} (w : Fin n → I) (F : I → M.D)
      [HasBiproduct F] (T : M.D), HasLattice (multiplicityAction w R F T)) ∧
    ∀ {I : Type u} [Finite I] {n : ℕ} (w : Fin n → I) (A : I → C)
      [HasBiproduct A] (S : C),
      (∃ (F : I → M.D) (_ : HasBiproduct F) (T : M.D),
        Realizes (multiplicityAction w R F T) (multiplicityAction w k A S)) ∧
      ∀ {V : Type v} [AddCommGroup V] [Module R V] [FiniteDimensional R V]
        (ρ : Representation R (stabilizer w) V),
        Realizes ρ (multiplicityAction w k A S) → HasLattice ρ

theorem uniform_lattices [CharZero k] [IsAlgClosed k] (spec : Palcoux.Proposition41)
    (pure : External.PureBraids) : UniformLattices.{u,v} k C := by
  obtain ⟨R,_,_,_,⟨M⟩⟩ := exists_braided_model k C
  refine ⟨R,inferInstance,inferInstance,inferInstance,M,?_,?_⟩
  · intro I _ n w F _ T
    exact word_lattice spec pure w (M.J.obj ∘ F) (M.J.obj T) _
      (M.word _ _ _ F T (fun _ => Iso.refl _) (Iso.refl _))
  intro I _ n w A _ S
  exact ⟨M.lift w A S,fun ρ => word_lattice spec pure w A S ρ⟩

end CatLib.Frobenius.Fields
