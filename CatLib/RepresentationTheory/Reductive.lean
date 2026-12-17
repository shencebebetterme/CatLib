/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:46:01 +08:00
-/
module

public import CatLib.RepresentationTheory.ZariskiClosure
public import CatLib.RepresentationTheory.UnipotentInvariants
public import CatLib.RepresentationTheory.Chevalley

/-! # Reductivity of completely reducible linear groups (EGNO 4.12.2)

Use the classical algebraic-group convention over an algebraically closed
field, in arbitrary characteristic. For a possibly disconnected closed
matrix group, reductivity means triviality of its connected unipotent
radical. The algebraic subgroups here are closed subgroups of geometric
points. See Milne, *Algebraic Groups*, 8.41
for the radical of a connected group.

The abstract normal-subgroup calculation holds over every field. We do
not infer geometric reductivity from complete reducibility of rational
points over an imperfect field.
-/

@[expose] public section
noncomputable section
namespace CatLib

namespace UnitGroup
variable (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R]
    (G : Subgroup Rˣ)

/-- A linear algebraic subgroup in the closed-points convention. -/
def IsZariskiClosed : Prop := @IsClosed Rˣ (zariski k R) (G : Set Rˣ)

/-- The normal connected closed unipotent subgroups of G. -/
def normalUnipotent : Set (Subgroup G) :=
  {U | U.Normal ∧
    @IsClosed Rˣ (zariski k R) (G.subtype '' (U : Set G)) ∧
    @IsConnected Rˣ (zariski k R) (G.subtype '' (U : Set G)) ∧
    ∀ x : U, IsNilpotent ((x.val.val : R) - 1)}

/-- The radical is characterized by its universal property among connected
normal unipotent algebraic subgroups. -/
def IsUnipotentRadical (U : Subgroup G) : Prop := IsGreatest (normalUnipotent k G) U

/-- EGNO allows disconnected groups. Only the connected unipotent
radical is required to be trivial. -/
def IsReductive [IsAlgClosed k] : Prop :=
  IsZariskiClosed k G ∧ IsUnipotentRadical k G ⊥

theorem bot_mem_normalUnipotent : (⊥ : Subgroup G) ∈ normalUnipotent k G := by
  let := zariski k R
  have eq : G.subtype '' ((⊥ : Subgroup G) : Set G) = {1} := by
    simp
  refine ⟨inferInstance, eq.symm ▸ isClosed_point k (1 : Rˣ), ?_, ?_⟩
  · rw [eq]
    exact isConnected_singleton
  · rintro ⟨x,hx⟩
    obtain rfl := Subgroup.mem_bot.mp hx
    simp

end UnitGroup

namespace RepresentationTheory
open UnitGroup
variable {k V G : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The inclusion action of a matrix group on V. -/
def definingRepresentation (H : Subgroup (Module.End k V)ˣ) : Representation k H V :=
  (Units.coeHom _).comp H.subtype

variable [FiniteDimensional k V]

/-- EGNO 4.12.2. A closed subgroup of GL(V) acting completely reducibly
has trivial unipotent radical, in every characteristic. -/
theorem reductive_of_semisimple [IsAlgClosed k] (H : Subgroup (Module.End k V)ˣ)
    (closed : IsZariskiClosed k H)
    [(definingRepresentation H).IsSemisimpleRepresentation] : IsReductive k H := by
  refine ⟨closed, bot_mem_normalUnipotent k H, ?_⟩
  rintro U ⟨normal, _, _, unip⟩
  exact (eq_bot_of_faithful_of_normal_unipotent (definingRepresentation H) U
    (fun _ _ h => Subtype.ext (Units.ext h)) unip).le

variable [Group G] (ρ : Representation k G V)

/-- The algebraic envelope of the image of ρ. -/
def algebraicEnvelope : Subgroup (Module.End k V)ˣ :=
  zariskiClosure k ρ.asGroupHom.range

omit [FiniteDimensional k V] in
/-- Passing to the algebraic envelope does not change complete reducibility. -/
theorem semisimple_envelope_iff :
    (definingRepresentation (algebraicEnvelope ρ)).IsSemisimpleRepresentation ↔
      ρ.IsSemisimpleRepresentation := by
  apply semisimple_iff_of_span_eq
  have H : ∀ S : Subgroup (Module.End k V)ˣ,
      Set.range (definingRepresentation S) = Units.val '' (S : Set (Module.End k V)ˣ) := by
    intro S
    ext a
    exact ⟨fun ⟨g,hg⟩ => ⟨g.val,g.property,hg⟩, fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩,h⟩⟩
  rw [H, algebraicEnvelope, span_zariskiClosure]
  congr 1
  ext a
  exact ⟨fun ⟨_,⟨g,rfl⟩,h⟩ => ⟨g,h⟩, fun ⟨g,h⟩ => ⟨ρ.asGroupHom g,⟨g,rfl⟩,h⟩⟩

/-- The algebraic envelope used by the group proof of EGNO 4.12.1. -/
theorem reductive_envelope [IsAlgClosed k] [ρ.IsSemisimpleRepresentation] :
    IsReductive k (algebraicEnvelope ρ) := by
  have := (semisimple_envelope_iff ρ).mpr inferInstance
  exact reductive_of_semisimple _ (isClosed_zariskiClosure k ρ.asGroupHom.range)

end RepresentationTheory
end CatLib
