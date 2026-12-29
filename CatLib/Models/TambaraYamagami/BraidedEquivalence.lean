/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:43:14 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.BasisEquivalence
public import CatLib.Models.TambaraYamagami.BraidingClassification
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braided equivalence of Tambara–Yamagami categories

A tensor equivalence permutes the summands of the duality square by
an isometry. The scalar on each such summand is independent of basis.
Preserving those scalars is exactly the condition of carrying one set of
braiding parameters to the other. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory TensorCategory FSymbol
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

section Parameters
variable {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    {χ : A → A → ℂˣ} {τ : ℂ} {ψ : B → B → ℂˣ} {σ : ℂ}

/-- An isometry of the tensor data preserving the refinement and the
chosen square root of the normalized Gauss sum. -/
structure BraidingIso (p : BraidingParameter χ τ) (q : BraidingParameter ψ σ)
    extends ParameterIso χ τ ψ σ where
  map_q (a : A) : q.q.val (equiv a) = p.q.val a
  map_root : q.α = p.α

namespace BraidingIso
variable {p : BraidingParameter χ τ} {q : BraidingParameter ψ σ}
    [DecidableEq A] [DecidableEq B]

theorem map_exchange (i : BraidingIso p q) (a b c : Label A) :
    let r := labelEquiv i.equiv
    q.exchange (r a) (r b) (r c) = p.exchange a b c := by
  cases a <;> cases b <;> cases c <;>
    simp [BraidingParameter.exchange,← map_add,i.map_pairing,i.map_q,i.map_root]

variable [IsParameterPair χ τ] [IsParameterPair ψ σ]

/-- The isometry acting on the duality square determines its effect on
the mixed exchanges as well. -/
def of_diagonal (i : ParameterIso χ τ ψ σ)
    (h : ∀ a, p.exchange .duality .duality (.grp a) =
      q.exchange .duality .duality (.grp (i.equiv a))) : BraidingIso p q := by
  have e : q.α = p.α := by
    simpa [BraidingParameter.exchange,p.q.property.zero,q.q.property.zero] using (h 0).symm
  refine ⟨i,fun a => Units.ext ?_,e⟩
  have w := h a
  simp only [BraidingParameter.exchange,e] at w
  exact mul_left_cancel₀ p.α_ne_zero ((div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _)).mp w)

end BraidingIso
end Parameters

namespace NormalBasis
variable {A B : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Fintype B] [DecidableEq B]
    {C D : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C]
    [CategoryTheory.Category D] [FusionCategory ℂ D]
    [BraidedCategory C] [BraidedCategory D]
    (P : NormalBasis A C) (Q : NormalBasis B D)

/-- The braiding parameters of the ambient braided category. -/
def parameter : BraidingParameter P.χ P.τ := P.braidingEquiv inferInstance

theorem rSymbol : P.basis.rSymbol = P.parameter.exchange := P.crossings _

theorem map_braided (E : LinearBraidedEquivalence ℂ C D) :
    ∃ i : BraidingIso P.parameter Q.parameter,
      ∀ a, Nonempty (E.equiv.functor.obj (P.basis.X a) ≅ Q.basis.X (labelEquiv i.equiv a)) := by
  obtain ⟨i,obj⟩ := P.map_labels Q E.equiv
  have h (a : A) := P.basis.rSymbol_square (Q.reindex i.equiv) E.equiv.functor
    (fun s => (obj s).some) .duality (.grp a)
  refine ⟨BraidingIso.of_diagonal i (fun a => ?_),obj⟩
  rw [← P.rSymbol,← Q.rSymbol]
  exact h a

/-- Each parameter isometry is realized on the specified simple objects by
a linear braided equivalence. -/
theorem braided_of_iso (i : BraidingIso P.parameter Q.parameter) :
    ∃ E : LinearBraidedEquivalence ℂ C D,
      ∀ a, Nonempty (E.equiv.functor.obj (P.basis.X a) ≅ Q.basis.X (labelEquiv i.equiv a)) := by
  have h : P.basis.rSymbol = (Q.reindex i.equiv).rSymbol := by
    funext a b c
    let r := labelEquiv i.equiv
    change P.basis.rSymbol a b c = Q.basis.rSymbol (r a) (r b) (r c)
    rw [P.rSymbol,Q.rSymbol]
    exact (i.map_exchange a b c).symm
  obtain ⟨_,u⟩ := Q.reindex_unital i.equiv
  obtain ⟨F,b,a,l,eq,obj⟩ := exists_braided_equivalence P.basis (Q.reindex i.equiv)
    (P.same_associator Q i.toParameterIso) h P.unital u P.generates (Q.reindex_generates i.equiv)
  exact ⟨{equiv := F.asEquivalence,braided := b,additive := a,linear := l},obj⟩

theorem braided_iff :
    Nonempty (LinearBraidedEquivalence ℂ C D) ↔ Nonempty (BraidingIso P.parameter Q.parameter) :=
  ⟨fun ⟨E⟩ => ⟨(P.map_braided Q E).choose⟩,fun ⟨i⟩ => ⟨(P.braided_of_iso Q i).choose⟩⟩

end NormalBasis
end CatLib.TambaraYamagami
