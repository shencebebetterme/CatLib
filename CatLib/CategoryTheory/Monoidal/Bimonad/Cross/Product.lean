/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:06:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Beck
public import CatLib.CategoryTheory.Monoidal.Bimonad.HopfAdjunction

/-! # Cross products of monads and Hopf monads -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]

variable (T : Monad C) (Q : Monad T.Algebra)

abbrev product := (T.adj.comp Q.adj).toMonad

theorem product_split (p : PreservesReflexive Q.toFunctor) {M N : Q.Algebra} (f g : M ⟶ N)
    [IsReflexivePair f g] [(Q.forget ⋙ T.forget).IsSplitPair f g] :
    HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) (Q.forget ⋙ T.forget) := by
  have : T.forget.IsSplitPair f.f g.f := inferInstanceAs
    ((Q.forget ⋙ T.forget).IsSplitPair f g)
  let := Monad.createsGSplitCoequalizersOfMonadic T.forget f.f g.f
  have : HasColimit (parallelPair f.f g.f ⋙ T.forget) := by
    rw [hasColimit_iff_of_iso (diagramIsoParallelPair _)]
    exact inferInstanceAs (HasCoequalizer (T.forget.map f.f) (T.forget.map g.f))
  have := hasColimit_of_created (parallelPair f.f g.f) T.forget
  have := preservesColimit_of_createsColimit_and_hasColimit (parallelPair f.f g.f) T.forget
  let L := parallelPair f g ⋙ Q.forget
  have t : parallelPair f.f g.f ≅ L := (diagramIsoParallelPair L).symm
  let := (PreservesReflexive.creates (T := Q) p f g).some
  have : HasColimit L := hasColimit_of_iso t.symm
  have := preservesColimit_of_createsColimit_and_hasColimit (parallelPair f g) Q.forget
  have := preservesColimit_of_iso_diagram T.forget t
  exact ⟨hasColimit_of_created _ Q.forget,by infer_instance⟩

theorem comparison (p : PreservesReflexive Q.toFunctor) :
    (Monad.comparison (T.adj.comp Q.adj)).IsEquivalence :=
  beck _ (fun f g _ _ => product_split T Q p f g)

variable [MonoidalCategory C] [IsBimonad T] [IsBimonad Q]

/-- Proposition 4.4, left. -/
theorem left_product (t : LeftFusionInvertible T) (q : LeftFusionInvertible Q) :
    LeftFusionInvertible (product T Q) :=
  fun X => Adjunction.left_at (T.adj.comp Q.adj) X (Adjunction.left_iso_comp T.adj Q.adj
    (fun Y => (Adjunction.left_iff T Y).mp (t Y)) (fun Y => (Adjunction.left_iff Q Y).mp (q Y)) X)

/-- Proposition 4.4, right. -/
theorem right_product (t : RightFusionInvertible T) (q : RightFusionInvertible Q) :
    RightFusionInvertible (product T Q) :=
  fun X Y => Adjunction.right_at (T.adj.comp Q.adj) Y (fun M =>
    Adjunction.right_iso_comp T.adj Q.adj
      (fun N Z => (Adjunction.right_iff T Z).mp (fun W => t W Z) N)
      (fun N Z => (Adjunction.right_iff Q Z).mp (fun W => q W Z) N) M Y) X

end CatLib.Bimonad.Cross
