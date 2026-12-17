/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:45:06 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.TransportTensor
public import CatLib.TensorCategory.Reconstruction.Quasi.Equivalence
public import CatLib.TensorCategory.Reconstruction.Quasi.TwistAssociator
public import CatLib.HopfAlgebra.QuasiGauge

/-! # Invariance of quasi-bialgebra reconstruction up to twist (EGNO 5.12.7) -/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory Functor.Monoidal Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [Abelian C] [Linear k C] [Abelian D] [Linear k D]
    {F : C ⥤ ModuleCat.{w} k} {G : D ⥤ ModuleCat.{w} k}
    (J : QuasiFiberStructure k F) (K : QuasiFiberStructure k G)
    (E : C ≌ D) [E.functor.Monoidal]
    [FiniteAbelianCategory k C] [FiniteAbelianCategory k D]
    (hJ : J.IsNormalized) (hK : K.IsNormalized)

/-- Transport the tensor comparison along a fiber isomorphism. Adjust its scale
at the unit so that the resulting change of comparison is a normalized twist. -/
def pullbackGaugeEquiv [E.functor.Linear k] (i : F ≅ E.functor ⋙ G) :
    (quasiBialgebra k G K hK).GaugeEquiv (quasiBialgebra k F J hJ) := by
  let L := K.precomp E
  let j := J.matchUnit L i
  let J' := J.pullback L j
  have hu : J.unitIso = J'.unitIso := by
    apply Iso.ext
    apply (cancel_mono (j.hom.app (𝟙_ C))).mp
    exact (J.matchUnit_unit L i).trans (J.pullback_unit L j).symm
  have hJ' := J.pullback_isNormalized L j (K.precomp_isNormalized E hK)
  have h : TensorCompatible J' K E j := fun X Y => J.pullback_tensor L j X Y
  refine ⟨pullback k F G E j, normalizedTwist k F J J' hJ hJ' hu,
    pullback_quasiCounit J K E j, ?_, ?_⟩
  · intro a
    rw [normalizedTwist_twistedDelta]
    exact h.comul a
  · rw [normalizedTwist_twistedAssociator]
    exact h.associator_val

/-- The ordinary isomorphism of fiber functors suffices. It need not preserve
the chosen tensor comparisons. -/
theorem gaugeEquiv_of_quasiFiberEquivalent (h : QuasiFiberEquivalent k F G) :
    Nonempty ((quasiBialgebra k G K hK).GaugeEquiv (quasiBialgebra k F J hJ)) := by
  obtain ⟨e, l, ⟨m⟩, ⟨i⟩⟩ := h
  exact ⟨pullbackGaugeEquiv J K e hJ hK i⟩

end CatLib.FiberEnd
