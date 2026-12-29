/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:55:19 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Multiplicity
public import CatLib.FusionCategory.FSymbol.OfSimples
public import CatLib.FusionCategory.FSymbol.Equivalence
public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Realizations of multiplicity-free tables on simple classes

A generating realization numbers the simple classes and recovers their
multiplicities. Conversely a multiplicity-free numbering supplies the
vertices of a unital realization. Equal associator tables then give a
linear tensor equivalence realizing the prescribed identification.
-/

@[expose] public section
noncomputable section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k S : Type*} [Field k] [Fintype S] {N : S → S → S → Prop}
    {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]
    (P : Realization k C N) (h : P.Generates)

/-- A generating family labels the simple classes without repetition. -/
def classes : S ≃ SimpleClass C :=
  SimpleClass.equivOfRepresentatives P.X (P.simple h) (by
    rintro a b ⟨i⟩
    by_contra ne
    have := P.simple h a
    exact (Semisimple.isEmpty_iso_of_homOrthogonal P.homOrthogonal ne
      (id_nonzero (P.X a))).false i) (by
    intro X _
    obtain ⟨a,⟨e⟩⟩ := Semisimple.exists_iso_of_simple
      (h.nonempty_decomposition P X).some
    exact ⟨a,⟨e.symm⟩⟩)

def repIso (a : S) : (P.classes h a).rep ≅ P.X a := by
  have := P.simple h a
  exact SimpleClass.repOfIso _

variable [∀ a b c, Decidable (N a b c)]

theorem multiplicity (a b c : S) :
    fusionMultiplicity k (P.X a) (P.X b) (P.X c) = if N a b c then 1 else 0 := by
  split
  · rename_i p
    apply (finrank_eq_one_iff_of_nonzero' _ (P.v_ne_zero p)).mpr
    exact fun f => ⟨_,(P.eq_coeff_smul_v f).symm⟩
  · rename_i p
    have z (f : P.X c ⟶ P.X a ⊗ P.X b) : f = 0 := by
      rw [P.eq_coeff_smul_v f, P.v_eq_zero _ _ _ p, smul_zero]
    let : Subsingleton (P.X c ⟶ P.X a ⊗ P.X b) := ⟨fun f g => (z f).trans (z g).symm⟩
    exact Module.finrank_zero_of_subsingleton

theorem classes_multiplicity (a b c : S) :
    fusionMultiplicity k (P.classes h a).rep (P.classes h b).rep (P.classes h c).rep =
      if N a b c then 1 else 0 :=
  (fusionMultiplicity_congr k (P.repIso h a) (P.repIso h b) (P.repIso h c)).trans
    (P.multiplicity a b c)

variable [DecidableEq S]

/-- Lift structure constants on simple classes to a complete set of
chosen trivalent inclusions and projections. -/
theorem of_numbering [IsAlgClosed k] (f : S ≃ SimpleClass C) (e : S)
    (u : f e = fusionUnitClass k)
    (hl : ∀ s t, N e s t ↔ s = t) (hr : ∀ s t, N s e t ↔ s = t)
    (t : ∀ a b c, fusionMultiplicity k (f a).rep (f b).rep (f c).rep =
      if N a b c then 1 else 0) :
    ∃ (Q : Realization k C N) (ε : 𝟙_ C ≅ Q.X e),
      Q.IsUnital e ε ∧ Q.Generates ∧ Q.X = fun a => (f a).rep := by
  let := AdmitsFusion.ofExisting k C
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  refine exists_of_simples (fun a => (f a).rep) (fun a => inferInstance)
    (fun a b ⟨i⟩ => f.injective (SimpleClass.eq_of_iso i)) ?_ e ?_ hl hr ?_ ?_
  · intro X _
    obtain ⟨a,p⟩ := f.surjective (SimpleClass.of X)
    exact ⟨a,⟨(SimpleClass.repOfIso X).symm ≪≫ eqToIso (congrArg SimpleClass.rep p.symm)⟩⟩
  · exact ⟨(fusionUnitClassRepIso k).symm ≪≫ eqToIso (congrArg SimpleClass.rep u.symm)⟩
  · exact fun a b c p => (t a b c).trans (ite_eq_left p)
  · exact fun a b c p => (t a b c).trans (ite_eq_right p)

/-- Equal F-symbols reconstruct a tensor equivalence on the chosen labels. -/
theorem tensor_equivalence (Q : Realization k D N)
    {e : S} {ε : 𝟙_ C ≅ P.X e} {δ : 𝟙_ D ≅ Q.X e}
    (hf : P.fSymbol = Q.fSymbol) (u : P.IsUnital e ε) (v : Q.IsUnital e δ)
    (p : P.Generates) (q : Q.Generates) :
    ∃ E : C ≌ D, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ s, Nonempty (E.functor.obj (P.X s) ≅ Q.X s) := by
  let := transferFunctor_isEquivalence P Q p q
  exact ⟨(transferFunctor P Q p).asEquivalence, (inferInstance : (transferFunctor P Q p).Linear k),
    ⟨(transferFunctorCoreMonoidal P Q p hf u v).toMonoidal⟩,
    fun s => ⟨transferFunctorObjIso P Q p (P.single s) (Q.single s)⟩⟩

end FSymbol.Realization
