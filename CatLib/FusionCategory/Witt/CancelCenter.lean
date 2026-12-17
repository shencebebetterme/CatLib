/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:20:34 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FreeLocalEmbedding
public import CatLib.FusionCategory.Witt.LagrangianExtension
public import CatLib.FusionCategory.Witt.Uniqueness

/-! # Cancelling a Drinfeld center in a braided product

For a product presentation `Z ≃ X ⊠ Y` and a Lagrangian algebra `L` in
`Y`, free induction on the first factor identifies `X` with the local
modules `Z_{G(L)}⁰`. In particular if both `Y` and `Z` are Drinfeld centers,
then `X` is a Drinfeld center as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}
  (p : Product X Y Z) (L : Mon Y.C) (lag : IsLagrangianAlgebra k L.X)

/-- Condensing the second factor at a Lagrangian algebra recovers the first
factor by the braided functor `V ↦ F(V) ⊗ G(L)`. -/
def localEquivalence :
    letI := LocalModules.braidedFusion k (p.G.obj L.X) (lag.1.map p.G p.gg)
    LinearBraidedEquivalence k X.C (Z.condense (p.G.obj L.X) (lag.1.map p.G p.gg)).C := by
  let A := p.G.obj L.X
  have ha : IsConnectedEtaleAlgebraObject k A := lag.1.map p.G p.gg
  have central : ∀ V, Centralizes (p.F.obj V) A :=
    (p.centralizer A).mp (p.G.obj_mem_essImage L.X)
  let := ha.1.1
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  let H := LocalModules.freeOn p.F A central
  let ff := LocalModules.freeOnFullyFaithful k p.F A central p.ff X.nd ha.2
  have dim : fusionFPDim k A = fusionFPDim k L.X :=
    fusionFPDim_map k p.G (fun V W => (Functor.Monoidal.μIso p.G V W).symm)
      (Functor.Monoidal.εIso p.G).symm L.X
  have eq : fusionGlobalFPDim (C := X.C) k = fusionGlobalFPDim (C := LocalModules A) k := by
    rw [LocalModules.globalFPDim k A ha Z.nd, dim, lag.2, ← p.globalFPDim,
      mul_div_cancel_right₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k Y.C)))]
  let : H.IsEquivalence := FusionImage.isEquivalence_of_globalFPDim k H ff eq
  let br : H.Braided := LocalModules.freeOnBraided p.F A central
  let ad : H.Additive := LocalModules.freeOnAdditive k p.F A central
  let lin : H.Linear k := LocalModules.freeOnLinear k p.F A central
  exact { equiv := H.asEquivalence, braided := br, additive := ad, linear := lin }

include p in
/-- If `Y` and `Z ≃ X ⊠ Y` admit Lagrangian algebras, so does `X`.
The algebra is obtained from a Lagrangian extension of `G(L)` in `Z`. -/
theorem cancel_center (hy : HasLagrangian Y) (hz : HasLagrangian Z) :
    HasLagrangian X := by
  obtain ⟨L,lag⟩ := hy
  let := LocalModules.braidedFusion k (p.G.obj L.X) (lag.1.map p.G p.gg)
  let e := p.localEquivalence L lag
  obtain ⟨A,ha⟩ := hz.condense (p.G.obj L.X) (lag.1.map p.G p.gg)
  exact ⟨e.symm.equiv.functor.mapMon.obj A, ha.map e.symm.equiv⟩

end CatLib.Witt.Product
