import CatLib.RepresentationTheory.CompactAveraging

open MeasureTheory CatLib.RepresentationTheory

example {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hc : ∀ v, Continuous (fun g ↦ ρ g v)) :
    ρ.IsSemisimpleRepresentation :=
  compactRepresentation_semisimple ρ hc (Measure.haar (G := G)).inv
