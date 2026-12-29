/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ConductorClassification
public import CatLib.Classification.RankFour.ConductorBounds

/-! # Table 1 via the center representation -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Theorem 1.1 via §§3–6. The isomorphism takes the distinguished basis
of a Table 1 ring to the simple classes of the supplied category. -/
theorem grothendieck_ring_iso_table_one_of_center_cyclotomic (rank : Fintype.card (SimpleClass C)=4)
    (action : ∀ sd : SelfDualSimples C, HasCenterCyclotomicAction sd) :
    ∃ (m : Model) (φ : m.table_laws.regularAlgebra ≃+* GrothendieckRing C)
      (e : Fin 4 ≃ SimpleClass C), ∀ i, φ (m.table_laws.basis i)=GrothendieckRing.of (e i).rep :=
  grothendieck_ring_iso_table_one_of_conductors rank (conductorBounds_of_center_cyclotomic rank action)

end Papers.Rank4
