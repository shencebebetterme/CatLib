import CatLib.RepresentationTheory.Reductive

open CatLib UnitGroup RepresentationTheory

variable {k V G : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Group G]

example (H : Subgroup (Module.End k V)ˣ) (closed : IsZariskiClosed k H)
    [(definingRepresentation H).IsSemisimpleRepresentation] :
    IsUnipotentRadical k H ⊥ :=
  (reductive_of_semisimple H closed).2

example (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] :
    IsReductive k (algebraicEnvelope ρ) :=
  reductive_envelope ρ

#print axioms UnitGroup.span_zariskiClosure
#print axioms UnitGroup.bot_mem_normalUnipotent
#print axioms RepresentationTheory.reductive_of_semisimple
#print axioms RepresentationTheory.semisimple_envelope_iff
#print axioms RepresentationTheory.reductive_envelope
