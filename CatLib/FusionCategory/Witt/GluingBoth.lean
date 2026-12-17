/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:17:34 +08:00
-/
module

public import CatLib.FusionCategory.Witt.GluingFactor
public import CatLib.FusionCategory.Witt.Comparison
public import CatLib.FusionCategory.SequentialCondensation

/-! # Condensation in both factors of a Witt product

Sequential condensation produces a single connected étale algebra in the
ambient category. The two condensed factors embed as complementary braided
subcategories and the resulting pure tensors have the expected carriers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory Limits LocalModules
open scoped CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}

section
variable (T : Z.C) [MonObj T] (hT : IsConnectedEtaleAlgebraObject k T)

/-- Flattening the two actions is linear as well as braided. -/
def flattenLinear :
    letI := hT.1.1
    letI := braidedFusion k T hT
    letI := (braidedFusion k T hT).rigid
    ∀ (D : CommMon (LocalModules T)), connectedEtale k (LocalModules T) D →
      letI := D.comm
      letI := ((ambientAlgebra T).obj D).comm
      LinearBraidedEquivalence k (LocalModules D.X) (LocalModules ((ambientAlgebra T).obj D).X) := by
  letI := hT.1.1
  letI := braidedFusion k T hT
  letI := (braidedFusion k T hT).rigid
  intro D hD
  letI := D.comm
  letI := ((ambientAlgebra T).obj D).comm
  refine { equiv := sequentialEquivalence T D, braided := sequentialEquivalenceBraided k T hT D hD,
           additive := ?_, linear := ?_ }
  · exact ⟨by intro M N f g; apply ObjectProperty.hom_ext; apply Monad.Algebra.Hom.ext; rfl⟩
  · exact ⟨by intro M N f a; apply ObjectProperty.hom_ext; apply Monad.Algebra.Hom.ext; rfl⟩

end

variable (p : Product X Y Z)
    (A : X.C) [MonObj A] (hA : IsConnectedEtaleAlgebraObject k A)
    (R : Y.C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject k R)

/-- A single algebra realizing the condensations in both factors, with
the product presentation of its local category and the carrier formula. -/
structure JointCondensation where
  L : Mon Z.C
  hL : IsConnectedEtaleAlgebraObject k L.X
  q : Product (X.condense A hA) (Y.condense R hR) (Z.condense L.X hL)
  carrier :
    letI := hL.1.1
    ∀ (V : LocalModules A) (W : LocalModules R),
      (LocalModules.forget L.X).obj (q.F.obj V ⊗ q.G.obj W) ≅ p.F.obj V.obj.A ⊗ p.G.obj W.obj.A

/-- Condense the first factor, then the second, and flatten the two
algebra actions to a single action using the sequential equivalence. -/
def condenseBoth : JointCondensation p A hA R hR := by
  let T := p.F.obj A
  have hT : IsConnectedEtaleAlgebraObject k T := hA.map p.F p.ff
  letI := hT.1.1
  letI := braidedFusion k T hT
  letI := (braidedFusion k T hT).rigid
  let q := p.condenseLeft A hA
  let s := q.condenseRight R hR
  letI : q.G.Braided := q.brG
  letI : q.G.Additive := q.addG
  letI : q.G.Linear k := q.linG
  have hB := hR.map q.G q.gg
  letI := hB.1.1
  let B : CommMon (LocalModules T) := CommMon.mk (q.G.obj R)
  let U := (ambientAlgebra T).obj B
  have hU : IsConnectedEtaleAlgebraObject k U.X :=
    (ambientAlgebra_connectedEtale_iff k T hT.1.2 B).mpr hB
  letI := U.comm
  letI := braidedFusion k U.X hU
  letI := braidedFusion k B.X hB
  let E := flattenLinear (Z := Z) T hT B hB
  let t : Product (X.condense A hA) (Y.condense R hR) (Z.condense U.X hU) :=
    s.postcompose E
  refine { L := U.toMon, hL := hU, q := t, carrier := ?_ }
  intro V W
  let u := Functor.Monoidal.μIso E.equiv.functor (s.F.obj V) (s.G.obj W)
  exact (LocalModules.forget U.X).mapIso u ≪≫
    (LocalModules.forget T).mapIso (q.condenseRight_forget R hR V W) ≪≫
    p.condenseLeft_forget A hA V W.obj.A

end CatLib.Witt.Product
